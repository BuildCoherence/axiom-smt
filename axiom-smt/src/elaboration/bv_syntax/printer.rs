use std::collections::HashMap;
use std::fmt::Write;

use super::*;

struct Instance<'a> {
    graph: &'a Prepared,
    parameters: Vec<Id>,
    resolved: HashMap<Id, Id>,
}

enum Step {
    Visit(usize, Id),
    Finish(usize, Id),
    Return(usize, Id, usize),
}

pub(super) fn print(
    graph: &Prepared,
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<String, Failure> {
    let mut instances = vec![Instance {
        graph,
        parameters: Vec::new(),
        resolved: HashMap::new(),
    }];
    let mut flat: Vec<PreparedNode> = Vec::new();
    let mut steps = vec![Step::Visit(0, graph.root)];
    let mut work = 0usize;
    while let Some(step) = steps.pop() {
        if work.is_multiple_of(POLL_INTERVAL) {
            control.poll().map_err(Failure::Stopped)?;
        }
        work = work.wrapping_add(1);
        match step {
            Step::Visit(instance, id) => {
                if instances[instance].resolved.contains_key(&id) {
                    continue;
                }
                let node = &instances[instance].graph.nodes[id];
                if let Kind::Parameter(index) = node.kind {
                    let result = instances[instance].parameters[index];
                    instances[instance].resolved.insert(id, result);
                    continue;
                }
                steps.push(Step::Finish(instance, id));
                match &node.kind {
                    Kind::Apply { arguments, .. }
                    | Kind::Call { arguments, .. }
                    | Kind::Function { arguments, .. } => {
                        steps.extend(arguments.iter().rev().map(|&id| Step::Visit(instance, id)))
                    }
                    _ => {}
                }
            }
            Step::Finish(instance, id) => {
                let node = &instances[instance].graph.nodes[id];
                let kind = match &node.kind {
                    Kind::Apply {
                        operator,
                        arguments,
                    } => Kind::Apply {
                        operator: *operator,
                        arguments: arguments
                            .iter()
                            .map(|id| instances[instance].resolved[id])
                            .collect(),
                    },
                    Kind::Function {
                        function,
                        arguments,
                    } => Kind::Function {
                        function: *function,
                        arguments: arguments
                            .iter()
                            .map(|id| instances[instance].resolved[id])
                            .collect(),
                    },
                    Kind::Call {
                        definition,
                        arguments,
                    } => {
                        let body = &environment.definitions[*definition].body;
                        let parameters = arguments
                            .iter()
                            .map(|id| instances[instance].resolved[id])
                            .collect();
                        let next = instances.len();
                        instances.push(Instance {
                            graph: body,
                            parameters,
                            resolved: HashMap::new(),
                        });
                        steps.push(Step::Return(instance, id, next));
                        steps.push(Step::Visit(next, body.root));
                        continue;
                    }
                    kind => kind.clone(),
                };
                if flat.len() >= budget {
                    return Err(Failure::Incomplete { bound: budget });
                }
                let result = flat.len();
                flat.push(PreparedNode {
                    kind,
                    sort: node.sort,
                    span: node.span.clone(),
                });
                instances[instance].resolved.insert(id, result);
            }
            Step::Return(instance, id, child) => {
                let root = instances[child].graph.root;
                let result = instances[child].resolved[&root];
                instances[instance].resolved.insert(id, result);
            }
        }
    }
    let names: HashSet<_> = flat
        .iter()
        .filter_map(|n| match &n.kind {
            Kind::Symbol(name) => Some(name.as_str()),
            Kind::Function { function, .. } => Some(environment.functions[*function].name.as_str()),
            _ => None,
        })
        .collect();
    let mut prefix = "_prepared".to_owned();
    while names.iter().any(|name| name.starts_with(&prefix)) {
        prefix.push('_');
    }
    let mut output = String::new();
    for (id, node) in flat.iter().enumerate() {
        if id.is_multiple_of(POLL_INTERVAL) {
            control.poll().map_err(Failure::Stopped)?;
        }
        write!(output, "(let ((|{prefix}{id}| ").unwrap();
        match &node.kind {
            Kind::Array { .. } => unreachable!("the printer has no array operations"),
            Kind::Boolean(value) => output.push_str(if *value { "true" } else { "false" }),
            Kind::Literal(value) => {
                let Sort::BitVector(width) = node.sort else {
                    unreachable!()
                };
                write!(output, "(_ bv{value} {})", width.get()).unwrap();
            }
            Kind::Symbol(name) => {
                write!(output, "|{name}|").unwrap();
            }
            Kind::Function {
                function,
                arguments,
            } => {
                write!(output, "(|{}|", environment.functions[*function].name).unwrap();
                for argument in arguments {
                    write!(output, " |{prefix}{argument}|").unwrap();
                }
                output.push(')');
            }
            Kind::Apply {
                operator,
                arguments,
            } => {
                output.push('(');
                match operator {
                    Operator::Extract(high, low) => {
                        write!(output, "(_ extract {high} {low})").unwrap();
                    }
                    Operator::Repeat(count)
                    | Operator::ZeroExtend(count)
                    | Operator::SignExtend(count)
                    | Operator::RotateLeft(count)
                    | Operator::RotateRight(count) => {
                        write!(output, "(_ {} {count})", operator.name()).unwrap();
                    }
                    _ => output.push_str(operator.name()),
                }
                for argument in arguments {
                    write!(output, " |{prefix}{argument}|").unwrap();
                }
                output.push(')');
            }
            Kind::Parameter(_) | Kind::Call { .. } => unreachable!("instantiated graph"),
        }
        output.push_str(")) ");
    }
    write!(output, "|{prefix}{}|", instances[0].resolved[&graph.root]).unwrap();
    for _ in &flat {
        output.push(')');
    }
    control.poll().map_err(Failure::Stopped)?;
    Ok(output)
}
