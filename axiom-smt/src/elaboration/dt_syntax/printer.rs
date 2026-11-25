use std::fmt::Write;

use super::*;

pub(super) use super::solver_access::{quote, sort};

fn template(
    template: &Template,
    head: &Head,
    signature: &Signature,
    meter: &mut Meter<'_>,
) -> Result<String, Failure> {
    enum Step {
        Type(Id),
        Text(String),
    }
    let mut pending = vec![Step::Type(template.root)];
    let mut output = String::new();
    while let Some(step) = pending.pop() {
        meter.node()?;
        match step {
            Step::Text(text) => output.push_str(&text),
            Step::Type(id) => match &template.nodes[id] {
                Type::Bool => output.push_str("Bool"),
                Type::Declared(id) => output.push_str(&quote(&signature.declared_sorts[*id])),
                Type::Parameter(id) => output.push_str(&quote(&head.parameters[*id])),
                Type::Apply { head, arguments } => {
                    let name = quote(&signature.heads[*head].name);
                    if arguments.is_empty() {
                        output.push_str(&name);
                    } else {
                        write!(output, "({name}").unwrap();
                        pending.push(Step::Text(")".into()));
                        for &argument in arguments.iter().rev() {
                            pending.push(Step::Type(argument));
                            pending.push(Step::Text(" ".into()));
                        }
                    }
                }
            },
        }
    }
    Ok(output)
}

pub(super) fn signature(
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<String, Failure> {
    let mut meter = Meter::new(control, budget)?;
    let signature = &environment.signature;
    let mut output = String::new();
    for name in &signature.declared_sorts {
        meter.node()?;
        writeln!(output, "(declare-sort {} 0)", quote(name)).unwrap();
    }
    for group in &signature.groups {
        meter.tick()?;
        output.push_str("(declare-datatypes (");
        for &id in group {
            meter.node()?;
            let head = &signature.heads[id];
            write!(output, "({} {})", quote(&head.name), head.parameters.len()).unwrap();
        }
        output.push_str(") (");
        for &id in group {
            let head = &signature.heads[id];
            if !head.parameters.is_empty() {
                output.push_str("(par (");
                for name in &head.parameters {
                    write!(output, "{} ", quote(name)).unwrap();
                }
                output.push_str(") ");
            }
            output.push('(');
            for &id in &head.constructors {
                meter.node()?;
                let constructor = &signature.constructors[id];
                write!(output, "({}", quote(&constructor.name)).unwrap();
                for field in &constructor.fields {
                    let sort = template(&field.sort, head, signature, &mut meter)?;
                    write!(output, " ({} {sort})", quote(&field.name)).unwrap();
                }
                output.push(')');
            }
            output.push(')');
            if !head.parameters.is_empty() {
                output.push(')');
            }
        }
        output.push_str("))\n");
    }
    for function in &environment.functions {
        meter.node()?;
        write!(output, "(declare-fun {} (", quote(&function.name)).unwrap();
        for &parameter in &function.parameters {
            let text = sort(parameter, &environment.sorts, signature, control, budget)?;
            write!(output, "{text} ").unwrap();
        }
        let text = sort(
            function.result,
            &environment.sorts,
            signature,
            control,
            budget,
        )?;
        writeln!(output, ") {text})").unwrap();
    }
    for definition in &environment.definitions {
        meter.node()?;
        write!(output, "(define-fun {} (", quote(&definition.name)).unwrap();
        for (name, id) in &definition.parameters {
            let text = sort(*id, &environment.sorts, signature, control, budget)?;
            write!(output, "({} {text})", quote(name)).unwrap();
        }
        let result = sort(
            definition.body.nodes[definition.body.root].sort,
            &definition.body.sorts,
            signature,
            control,
            budget,
        )?;
        let body = print_parameters(
            &definition.body,
            environment,
            &definition.parameters,
            control,
            budget,
        )?;
        writeln!(output, ") {result} {body})").unwrap();
    }
    meter.finish()?;
    Ok(output)
}

struct Region {
    parent: usize,
    depth: usize,
    root: Id,
    nodes: Vec<Id>,
}

fn common(mut left: usize, mut right: usize, regions: &[Region]) -> usize {
    while left != right {
        if regions[left].depth >= regions[right].depth {
            left = regions[left].parent;
        } else {
            right = regions[right].parent;
        }
    }
    left
}

fn dependency(owners: &mut [Option<usize>], id: Id, region: usize, regions: &[Region]) {
    owners[id] = Some(owners[id].map_or(region, |old| common(old, region, regions)));
}

enum Step {
    Region(usize),
    Node(Id),
    Text(String),
    Reference(Id),
}

pub(super) fn print(
    graph: &Prepared,
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<String, Failure> {
    print_parameters(graph, environment, &[], control, budget)
}

fn print_parameters(
    graph: &Prepared,
    environment: &Environment,
    parameters: &[(String, Sort)],
    control: &CheckControl,
    budget: usize,
) -> Result<String, Failure> {
    let mut meter = Meter::new(control, budget)?;
    let mut regions = vec![Region {
        parent: 0,
        depth: 0,
        root: graph.root,
        nodes: Vec::new(),
    }];
    let mut owners = vec![None; graph.nodes.len()];
    let mut branches: HashMap<(Id, usize), usize> = HashMap::new();
    owners[graph.root] = Some(0);
    for (id, node) in graph.nodes.iter().enumerate().rev() {
        meter.node()?;
        let Some(region) = owners[id] else {
            continue;
        };
        match &node.kind {
            Kind::Apply { arguments, .. }
            | Kind::Constructor { arguments, .. }
            | Kind::Call { arguments, .. }
            | Kind::Function { arguments, .. } => {
                for &id in arguments {
                    dependency(&mut owners, id, region, &regions);
                }
            }
            Kind::Selector { argument, .. } | Kind::Tester { argument, .. } => {
                dependency(&mut owners, *argument, region, &regions)
            }
            Kind::Match { scrutinee, cases } => {
                dependency(&mut owners, *scrutinee, region, &regions);
                for (index, case) in cases.iter().enumerate() {
                    meter.tick()?;
                    let child = regions.len();
                    regions.push(Region {
                        parent: region,
                        depth: regions[region].depth + 1,
                        root: case.body,
                        nodes: Vec::new(),
                    });
                    branches.insert((id, index), child);
                    dependency(&mut owners, case.body, child, &regions);
                    for &id in &case.binders {
                        dependency(&mut owners, id, child, &regions);
                    }
                }
            }
            _ => {}
        }
        if !matches!(node.kind, Kind::Bound(_) | Kind::Parameter(_)) {
            regions[region].nodes.push(id);
        }
    }
    for region in &mut regions {
        region.nodes.reverse();
    }
    let mut prefix = "_dt_prepared".to_owned();
    while environment
        .symbols
        .keys()
        .any(|name| name.starts_with(&prefix))
        || parameters.iter().any(|(name, _)| name.starts_with(&prefix))
    {
        meter.tick()?;
        prefix.push('_');
    }
    let reference = |id: Id| {
        if let Kind::Parameter(index) = graph.nodes[id].kind {
            quote(&parameters[index].0)
        } else {
            format!("{prefix}{id}")
        }
    };
    let mut pending = vec![Step::Region(0)];
    let mut output = String::new();
    while let Some(step) = pending.pop() {
        meter.tick()?;
        match step {
            Step::Text(text) => output.push_str(&text),
            Step::Reference(id) => output.push_str(&reference(id)),
            Step::Region(id) => {
                let region = &regions[id];
                pending.push(Step::Text(")".repeat(region.nodes.len())));
                pending.push(Step::Reference(region.root));
                for &id in region.nodes.iter().rev() {
                    pending.push(Step::Text(")) ".into()));
                    pending.push(Step::Node(id));
                    pending.push(Step::Text(format!("(let (({} ", reference(id))));
                }
            }
            Step::Node(id) => {
                let node = &graph.nodes[id];
                match &node.kind {
                    Kind::Boolean(value) => output.push_str(if *value { "true" } else { "false" }),
                    Kind::Symbol(name) => output.push_str(&quote(name)),
                    Kind::Bound(_) | Kind::Parameter(_) => output.push_str(&reference(id)),
                    Kind::Selector {
                        constructor,
                        field,
                        argument,
                    } => {
                        write!(
                            output,
                            "({} {})",
                            quote(
                                &environment.signature.constructors[*constructor].fields[*field]
                                    .name
                            ),
                            reference(*argument)
                        )
                        .unwrap();
                    }
                    Kind::Tester {
                        constructor,
                        argument,
                    } => {
                        write!(
                            output,
                            "((_ is {}) {})",
                            quote(&environment.signature.constructors[*constructor].name),
                            reference(*argument)
                        )
                        .unwrap();
                    }
                    Kind::Match { scrutinee, cases } => {
                        write!(output, "(match {} (", reference(*scrutinee)).unwrap();
                        pending.push(Step::Text("))".into()));
                        for (index, case) in cases.iter().enumerate().rev() {
                            pending.push(Step::Text(")".into()));
                            pending.push(Step::Region(branches[&(id, index)]));
                            let pattern = if let Some(constructor) = case.constructor {
                                let name =
                                    quote(&environment.signature.constructors[constructor].name);
                                if case.binders.is_empty() {
                                    name
                                } else {
                                    format!(
                                        "({name} {})",
                                        case.binders
                                            .iter()
                                            .map(|&id| reference(id))
                                            .collect::<Vec<_>>()
                                            .join(" ")
                                    )
                                }
                            } else {
                                reference(case.binders[0])
                            };
                            pending.push(Step::Text(format!("({pattern} ")));
                        }
                    }
                    Kind::Apply {
                        operator,
                        arguments,
                    } => {
                        write!(output, "({}", operator.name()).unwrap();
                        for &argument in arguments {
                            write!(output, " {}", reference(argument)).unwrap();
                        }
                        output.push(')');
                    }
                    Kind::Constructor {
                        constructor,
                        arguments,
                    } => {
                        let text = sort(
                            node.sort,
                            &graph.sorts,
                            &environment.signature,
                            control,
                            budget,
                        )?;
                        let name = quote(&environment.signature.constructors[*constructor].name);
                        if arguments.is_empty() {
                            write!(output, "(as {name} {text})").unwrap();
                        } else {
                            write!(output, "((as {name} {text})").unwrap();
                            for &argument in arguments {
                                write!(output, " {}", reference(argument)).unwrap();
                            }
                            output.push(')');
                        }
                    }
                    Kind::Function {
                        function,
                        arguments,
                    }
                    | Kind::Call {
                        definition: function,
                        arguments,
                    } => {
                        let name = if matches!(node.kind, Kind::Call { .. }) {
                            &environment.definitions[*function].name
                        } else {
                            &environment.functions[*function].name
                        };
                        if arguments.is_empty() {
                            output.push_str(&quote(name));
                        } else {
                            write!(output, "({}", quote(name)).unwrap();
                            for &argument in arguments {
                                write!(output, " {}", reference(argument)).unwrap();
                            }
                            output.push(')');
                        }
                    }
                }
            }
        }
    }
    meter.finish()?;
    Ok(output)
}
