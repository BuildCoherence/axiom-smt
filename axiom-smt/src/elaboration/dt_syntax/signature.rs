use std::collections::VecDeque;

use super::*;

enum SortStep<'a> {
    Visit(Node<'a>, bool),
    Finish(Node<'a>, usize, usize),
}

fn template(
    root: Node<'_>,
    environment: &Environment,
    parameters: &[String],
    group_first: Option<usize>,
    meter: &mut Meter<'_>,
) -> Result<Template, Failure> {
    let parameters: HashMap<_, _> = parameters
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();
    let mut pending = vec![SortStep::Visit(root, false)];
    let mut results = Vec::new();
    let mut nodes = Vec::new();
    while let Some(step) = pending.pop() {
        meter.tick()?;
        let kind = match step {
            SortStep::Visit(form, nested) => {
                let (head, arguments) = match form.kind() {
                    NodeKind::Atom(_) => (form, Vec::new()),
                    NodeKind::List(_) => {
                        let mut items = list(form)?;
                        if items.len() < 2 {
                            return Err(outside(form, "sort application").into());
                        }
                        (items.remove(0), items)
                    }
                };
                let name = identifier(head).ok_or_else(|| outside(head, spelling(head)))?;
                if let Some(&index) = parameters.get(name) {
                    sort_arity(form, name, 0, arguments.len())?;
                    Type::Parameter(index)
                } else if matches!(
                    name,
                    "Int" | "Real" | "Array" | "BitVec" | "String" | "RegLan"
                ) {
                    return Err(outside(head, name).into());
                } else if name == "Bool" {
                    sort_arity(form, name, 0, arguments.len())?;
                    Type::Bool
                } else {
                    match environment.sort_symbols.get(name) {
                        Some(Symbol::Sort(id)) => {
                            sort_arity(form, name, 0, arguments.len())?;
                            Type::Declared(*id)
                        }
                        Some(Symbol::Head(id)) => {
                            if nested && group_first.is_some_and(|first| *id >= first) {
                                return Err(
                                    outside(form, "group head below a sort argument").into()
                                );
                            }
                            sort_arity(
                                form,
                                name,
                                environment.signature.heads[*id].parameters.len(),
                                arguments.len(),
                            )?;
                            pending.push(SortStep::Finish(form, *id, arguments.len()));
                            pending.extend(
                                arguments
                                    .into_iter()
                                    .rev()
                                    .map(|arg| SortStep::Visit(arg, true)),
                            );
                            continue;
                        }
                        _ => return Err(error(head, ErrorKind::UnknownSort(name.into())).into()),
                    }
                }
            }
            SortStep::Finish(_form, head, count) => Type::Apply {
                head,
                arguments: results.split_off(results.len() - count).into_boxed_slice(),
            },
        };
        meter.node()?;
        results.push(nodes.len());
        nodes.push(kind);
    }
    Ok(Template {
        nodes,
        root: results.pop().expect("one sort result"),
    })
}

fn sort_arity(form: Node<'_>, name: &str, expected: usize, actual: usize) -> Result<(), Error> {
    if expected == actual {
        Ok(())
    } else {
        Err(error(
            form,
            ErrorKind::SortArity {
                name: name.into(),
                expected,
                actual,
            },
        ))
    }
}

pub(super) fn instantiate(
    template: &Template,
    parameters: &[Sort],
    sorts: &mut Sorts,
    meter: &mut Meter<'_>,
) -> Result<Sort, Failure> {
    let mut results = Vec::with_capacity(template.nodes.len());
    for kind in &template.nodes {
        meter.tick()?;
        let result = match kind {
            Type::Bool => BOOL,
            Type::Declared(id) => sorts.intern(SortKind::Declared(*id), meter)?,
            Type::Parameter(index) => parameters[*index],
            Type::Apply { head, arguments } => sorts.intern(
                SortKind::Instance {
                    head: *head,
                    arguments: arguments.iter().map(|&i| results[i]).collect(),
                },
                meter,
            )?,
        };
        results.push(result);
    }
    Ok(results[template.root])
}

pub(crate) fn read_sort(
    form: Node<'_>,
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<(Sort, Sorts), Failure> {
    let mut meter = Meter::new(control, budget)?;
    let mut sorts = environment.sorts.clone();
    let result = concrete(form, environment, &mut sorts, &mut meter)?;
    meter.finish()?;
    Ok((result, sorts))
}

pub(super) fn concrete(
    form: Node<'_>,
    environment: &Environment,
    sorts: &mut Sorts,
    meter: &mut Meter<'_>,
) -> Result<Sort, Failure> {
    let template = template(form, environment, &[], None, meter)?;
    instantiate(&template, &[], sorts, meter)
}

fn body(form: Node<'_>) -> Result<(Vec<Node<'_>>, Vec<Node<'_>>), Error> {
    let items = list(form)?;
    if items.first().is_some_and(|n| keyword(*n, "par")) {
        arity(form, "par", 3, Some(3), items.len())?;
        Ok((list(items[1])?, list(items[2])?))
    } else {
        Ok((Vec::new(), items))
    }
}

fn group(
    form: Node<'_>,
    environment: &mut Environment,
    meter: &mut Meter<'_>,
) -> Result<(), Failure> {
    let items = list(form)?;
    let name = atom(items[0]).unwrap_or("");
    arity(form, name, 3, Some(3), items.len())?;
    let mut heads = Vec::new();
    let bodies = if name == "declare-datatype" {
        let (parameters, _) = body(items[2])?;
        heads.push((items[1], parameters.len()));
        vec![items[2]]
    } else {
        for declaration in list(items[1])? {
            meter.tick()?;
            let pair = list(declaration)?;
            arity(declaration, "datatype head", 2, Some(2), pair.len())?;
            heads.push((pair[0], count(pair[1])?));
        }
        list(items[2])?
    };
    arity(form, "datatype group", 1, None, heads.len())?;
    arity(
        items[2],
        "datatype bodies",
        heads.len(),
        Some(heads.len()),
        bodies.len(),
    )?;
    let first = environment.signature.heads.len();
    for ((name, expected), body_form) in heads.iter().zip(&bodies) {
        let (parameters, _) = body(*body_form)?;
        let text = identifier(*name).ok_or_else(|| outside(*name, spelling(*name)))?;
        sort_arity(*body_form, text, *expected, parameters.len())?;
    }
    let mut group = Vec::new();
    for (name, arity) in &heads {
        meter.node()?;
        if *arity > meter.bound.saturating_sub(meter.nodes) {
            return Err(Failure::Incomplete { bound: meter.bound });
        }
        let text = environment.vacant(*name, Namespace::Sort)?;
        let id = environment.signature.heads.len();
        environment.signature.heads.push(Head {
            name: text.clone(),
            parameters: vec![String::new(); *arity],
            constructors: Vec::new(),
        });
        environment.sort_symbols.insert(text, Symbol::Head(id));
        group.push(id);
    }
    for ((name, expected), body_form) in heads.iter().zip(bodies) {
        meter.tick()?;
        let id = match environment.sort_symbols[identifier(*name).expect("validated head")] {
            Symbol::Head(id) => id,
            _ => unreachable!(),
        };
        let (params, constructors) = body(body_form)?;
        sort_arity(
            body_form,
            &environment.signature.heads[id].name,
            *expected,
            params.len(),
        )?;
        arity(body_form, "constructors", 1, None, constructors.len())?;
        let mut parameters = Vec::new();
        let mut seen = HashSet::new();
        for param in params {
            meter.tick()?;
            let name = binder(param)?;
            if !seen.insert(name) {
                return Err(error(param, ErrorKind::DuplicateParameter(name.into())).into());
            }
            if matches!(environment.sort_symbols.get(name), Some(Symbol::Head(_))) {
                return Err(error(param, ErrorKind::ParameterShadowsHead(name.into())).into());
            }
            parameters.push(name.into());
        }
        environment.signature.heads[id].parameters = parameters.clone();
        for constructor in constructors {
            meter.node()?;
            let (name, fields) = if matches!(constructor.kind(), NodeKind::Atom(_)) {
                (constructor, Vec::new())
            } else {
                let mut fields = list(constructor)?;
                arity(constructor, "constructor", 1, None, fields.len())?;
                (fields.remove(0), fields)
            };
            let text = environment.vacant(name, Namespace::Function)?;
            let constructor_id = environment.signature.constructors.len();
            environment
                .symbols
                .insert(text.clone(), Symbol::Constructor(constructor_id));
            let mut prepared_fields = Vec::new();
            for field in fields {
                meter.node()?;
                let pair = list(field)?;
                arity(field, "selector", 2, Some(2), pair.len())?;
                let text = environment.vacant(pair[0], Namespace::Function)?;
                let sort = template(pair[1], environment, &parameters, Some(first), meter)?;
                environment.symbols.insert(
                    text.clone(),
                    Symbol::Selector {
                        constructor: constructor_id,
                        field: prepared_fields.len(),
                    },
                );
                prepared_fields.push(Field { name: text, sort });
            }
            environment.signature.constructors.push(Constructor {
                name: text,
                head: id,
                fields: prepared_fields,
            });
            environment.signature.heads[id]
                .constructors
                .push(constructor_id);
        }
    }
    well_founded(form, &environment.signature, &group, meter)?;
    environment.signature.groups.push(group);
    Ok(())
}

fn well_founded(
    form: Node<'_>,
    signature: &Signature,
    group: &[usize],
    meter: &mut Meter<'_>,
) -> Result<(), Failure> {
    let first = group[0];
    let mut dependants = vec![Vec::new(); group.len()];
    let mut constructors = Vec::new();
    let mut queue = VecDeque::new();
    for &head in group {
        for &id in &signature.heads[head].constructors {
            meter.tick()?;
            let mut required = HashSet::new();
            for field in &signature.constructors[id].fields {
                for kind in &field.sort.nodes {
                    meter.tick()?;
                    if let Type::Apply { head, .. } = kind {
                        if *head >= first {
                            required.insert(*head - first);
                        }
                    }
                }
            }
            let index = constructors.len();
            constructors.push((head - first, required.len()));
            for dependency in required {
                dependants[dependency].push(index);
            }
            if constructors[index].1 == 0 {
                queue.push_back(head - first);
            }
        }
    }
    let mut ground = vec![false; group.len()];
    while let Some(head) = queue.pop_front() {
        meter.tick()?;
        if std::mem::replace(&mut ground[head], true) {
            continue;
        }
        for &constructor in &dependants[head] {
            meter.tick()?;
            constructors[constructor].1 -= 1;
            if constructors[constructor].1 == 0 {
                queue.push_back(constructors[constructor].0);
            }
        }
    }
    for (&head, ground) in group.iter().zip(ground) {
        if !ground {
            return Err(error(
                form,
                ErrorKind::NotWellFounded(signature.heads[head].name.clone()),
            )
            .into());
        }
    }
    Ok(())
}

pub(crate) fn declare(
    form: Node<'_>,
    environment: &Environment,
    logic: Logic,
    control: &CheckControl,
    budget: usize,
) -> Result<Environment, Failure> {
    let mut meter = Meter::new(control, budget)?;
    let mut staged = environment.clone();
    let items = list(form)?;
    arity(form, "declaration", 1, None, items.len())?;
    let name = atom(items[0]).ok_or_else(|| outside(items[0], spelling(items[0])))?;
    match name {
        "declare-datatypes" | "declare-datatype" => group(form, &mut staged, &mut meter)?,
        "declare-sort" => {
            arity(form, name, 3, Some(3), items.len())?;
            if count(items[2])? != 0 {
                return Err(outside(items[2], "declare-sort with nonzero arity").into());
            }
            let name = staged.vacant(items[1], Namespace::Sort)?;
            meter.node()?;
            let id = staged.signature.declared_sorts.len();
            staged.signature.declared_sorts.push(name.clone());
            staged.sort_symbols.insert(name, Symbol::Sort(id));
        }
        "declare-const" | "declare-fun" => {
            let const_form = name == "declare-const";
            let count = if const_form { 3 } else { 4 };
            arity(form, name, count, Some(count), items.len())?;
            let name = staged.vacant(items[1], Namespace::Function)?;
            let mut sorts = staged.sorts.clone();
            let mut parameters = Vec::new();
            if !const_form {
                let args = list(items[2])?;
                if logic == Logic::Dt && !args.is_empty() {
                    return Err(
                        outside(form, "nonzero-arity uninterpreted function in QF_DT").into(),
                    );
                }
                for arg in args {
                    parameters.push(concrete(arg, &staged, &mut sorts, &mut meter)?);
                }
            }
            let result = concrete(items[count - 1], &staged, &mut sorts, &mut meter)?;
            meter.node()?;
            let id = staged.functions.len();
            staged.functions.push(Function {
                name: name.clone(),
                parameters,
                result,
            });
            staged.symbols.insert(name, Symbol::Function(id));
            staged.sorts = sorts;
        }
        "define-fun" => {
            arity(form, name, 5, Some(5), items.len())?;
            let name = staged.vacant(items[1], Namespace::Function)?;
            let mut sorts = staged.sorts.clone();
            let mut parameters = Vec::new();
            let mut seen = HashSet::new();
            for param in list(items[2])? {
                meter.tick()?;
                let pair = list(param)?;
                arity(param, "parameter", 2, Some(2), pair.len())?;
                let name = binder(pair[0])?;
                if !seen.insert(name) {
                    return Err(error(pair[0], ErrorKind::DuplicateParameter(name.into())).into());
                }
                parameters.push((
                    name.into(),
                    concrete(pair[1], &staged, &mut sorts, &mut meter)?,
                ));
            }
            let result = concrete(items[3], &staged, &mut sorts, &mut meter)?;
            staged.sorts = sorts;
            let definition = term::prepare_definition(
                items[4],
                &staged,
                name.clone(),
                parameters,
                result,
                control,
                budget.saturating_sub(meter.nodes),
            )?;
            staged.sorts = definition.body.sorts.clone();
            let id = staged.definitions.len();
            staged.definitions.push(definition);
            staged.symbols.insert(name, Symbol::Definition(id));
        }
        _ => return Err(outside(items[0], name).into()),
    }
    meter.finish()?;
    Ok(staged)
}

pub(super) fn infer(
    form: Node<'_>,
    template: &Template,
    found: Sort,
    parameters: &mut [Option<Sort>],
    sorts: &mut Sorts,
    meter: &mut Meter<'_>,
) -> Result<(), Failure> {
    let mut pending = vec![(template.root, found)];
    while let Some((id, found)) = pending.pop() {
        meter.tick()?;
        match &template.nodes[id] {
            Type::Parameter(index) => {
                if let Some(expected) = parameters[*index] {
                    same_sort(form, expected, found)?;
                } else {
                    parameters[*index] = Some(found);
                }
            }
            Type::Bool => same_sort(form, BOOL, found)?,
            Type::Declared(id) => {
                let expected = sorts.intern(SortKind::Declared(*id), meter)?;
                same_sort(form, expected, found)?;
            }
            Type::Apply { head, arguments } => {
                if let SortKind::Instance {
                    head: found_head,
                    arguments: actual,
                } = &sorts.nodes[found]
                {
                    if head == found_head {
                        pending.extend(arguments.iter().copied().zip(actual.iter().copied()));
                        continue;
                    }
                }
                let expected = ExpectedSort::Datatype(*head);
                return Err(error(form, ErrorKind::SortMismatch { expected, found }).into());
            }
        }
    }
    Ok(())
}
