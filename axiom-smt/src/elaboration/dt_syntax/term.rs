use super::*;

enum Target {
    Core(Operator),
    Constructor(usize, Option<Sort>),
    Selector(usize, usize),
    Tester(usize),
    Function(usize),
    Definition(usize),
}

struct Pattern<'a> {
    form: Node<'a>,
    constructor: Option<usize>,
    names: Vec<(String, Sort)>,
    body: Node<'a>,
}

enum Step<'a> {
    Visit(Node<'a>),
    Apply(Node<'a>, Target, usize),
    Bind {
        names: Vec<String>,
        count: usize,
        body: Node<'a>,
    },
    Restore(Vec<(String, Option<Id>)>),
    MatchStart(Node<'a>, Node<'a>),
    Branch(Pattern<'a>),
    BranchFinish {
        form: Node<'a>,
        body: Node<'a>,
        constructor: Option<usize>,
        binders: Vec<Id>,
        restore: Vec<(String, Option<Id>)>,
    },
    MatchFinish(Node<'a>, Id, usize),
}

struct Builder<'a> {
    environment: &'a Environment,
    nodes: Vec<PreparedNode>,
    sorts: Sorts,
    locals: HashMap<String, Id>,
    constants: HashMap<String, Id>,
    calls: HashMap<(usize, Vec<Id>), Id>,
    booleans: [Option<Id>; 2],
    meter: Meter<'a>,
    binding_forms: usize,
    occurrences: BTreeMap<&'static str, usize>,
}

impl Builder<'_> {
    fn push(&mut self, form: Node<'_>, kind: Kind, sort: Sort) -> Result<Id, Failure> {
        self.meter.node()?;
        let id = self.nodes.len();
        self.nodes.push(PreparedNode {
            kind,
            sort,
            span: form.span(),
        });
        Ok(id)
    }

    fn symbol(&mut self, form: Node<'_>, name: &str) -> Result<Id, Failure> {
        if !self.locals.contains_key(name)
            && matches!(
                self.environment.symbols.get(name),
                Some(Symbol::Constructor(_))
            )
        {
            *self.occurrences.entry("constructor").or_default() += 1;
        }
        if let Some(&id) = self.locals.get(name).or_else(|| self.constants.get(name)) {
            return Ok(id);
        }
        if name == "true" || name == "false" {
            let value = name == "true";
            let index = usize::from(value);
            if let Some(id) = self.booleans[index] {
                return Ok(id);
            }
            let id = self.push(form, Kind::Boolean(value), BOOL)?;
            self.booleans[index] = Some(id);
            return Ok(id);
        }
        let target = self.target(form)?;
        let id = self.apply(form, target, Vec::new())?;
        self.constants.insert(name.into(), id);
        Ok(id)
    }

    fn target(&mut self, form: Node<'_>) -> Result<Target, Failure> {
        if let NodeKind::List(_) = form.kind() {
            let items = list(form)?;
            let name = items.first().filter(|f|!matches!(f.kind(),NodeKind::Atom(token) if token.kind()==TokenKind::QuotedSymbol)).and_then(|f| atom(*f)).unwrap_or("");
            match name {
                "_" => {
                    arity(form, "tester", 3, Some(3), items.len())?;
                    if atom(items[1]) != Some("is") {
                        return Err(outside(form, "indexed datatype identifier").into());
                    }
                    let name = identifier(items[2])
                        .ok_or_else(|| outside(items[2], spelling(items[2])))?;
                    if let Some(Symbol::Constructor(id)) = self.environment.symbols.get(name) {
                        return Ok(Target::Tester(*id));
                    }
                    return Err(error(items[2], ErrorKind::UnknownSymbol(name.into())).into());
                }
                "as" => {
                    arity(form, "as", 3, Some(3), items.len())?;
                    let name = identifier(items[1])
                        .ok_or_else(|| outside(items[1], spelling(items[1])))?;
                    let Some(Symbol::Constructor(id)) = self.environment.symbols.get(name) else {
                        return Err(error(items[1], ErrorKind::UnknownSymbol(name.into())).into());
                    };
                    let sort = signature::concrete(
                        items[2],
                        self.environment,
                        &mut self.sorts,
                        &mut self.meter,
                    )?;
                    return Ok(Target::Constructor(*id, Some(sort)));
                }
                _ => return Err(outside(form, "qualified datatype identifier").into()),
            }
        }
        let name = identifier(form).ok_or_else(|| outside(form, spelling(form)))?;
        if self.locals.contains_key(name) {
            return Err(outside(form, format!("application of bound variable {name}")).into());
        }
        if let Some(op) = Operator::parse(name) {
            return Ok(Target::Core(op));
        }
        let target = match self.environment.symbols.get(name) {
            Some(Symbol::Constructor(id)) => Some(Target::Constructor(*id, None)),
            Some(Symbol::Selector { constructor, field }) => {
                Some(Target::Selector(*constructor, *field))
            }
            Some(Symbol::Function(id)) => Some(Target::Function(*id)),
            Some(Symbol::Definition(id)) => Some(Target::Definition(*id)),
            _ => None,
        };
        if let Some(target) = target {
            return Ok(target);
        }
        if name.starts_with("is-") {
            return Err(outside(form, "legacy tester is-c").into());
        }
        if matches!(
            name,
            "+" | "-"
                | "*"
                | "/"
                | "<"
                | ">"
                | "<="
                | ">="
                | "div"
                | "mod"
                | "select"
                | "store"
                | "concat"
                | "to_real"
                | "to_int"
        ) || name.starts_with("bv")
            || name.starts_with("str.")
            || name.starts_with("re.")
        {
            return Err(outside(form, name).into());
        }
        Err(error(form, ErrorKind::UnknownSymbol(name.into())).into())
    }

    fn apply(&mut self, form: Node<'_>, target: Target, arguments: Vec<Id>) -> Result<Id, Failure> {
        match target {
            Target::Core(operator) => {
                let (minimum, maximum) = operator.arity();
                arity(form, operator.name(), minimum, maximum, arguments.len())?;
                let sort = match operator {
                    Operator::Ite => {
                        self.expect(arguments[0], BOOL)?;
                        let result = self.nodes[arguments[1]].sort;
                        self.expect(arguments[2], result)?;
                        result
                    }
                    Operator::Equal | Operator::Distinct => {
                        let result = self.nodes[arguments[0]].sort;
                        for &argument in &arguments {
                            self.expect(argument, result)?;
                        }
                        BOOL
                    }
                    _ => {
                        for &argument in &arguments {
                            self.expect(argument, BOOL)?;
                        }
                        BOOL
                    }
                };
                let occurrence = match operator {
                    Operator::Ite
                        if matches!(self.sorts.nodes[sort], SortKind::Instance { .. }) =>
                    {
                        Some("datatype ite")
                    }
                    Operator::Equal
                        if matches!(
                            self.sorts.nodes[self.nodes[arguments[0]].sort],
                            SortKind::Instance { .. }
                        ) =>
                    {
                        Some("datatype equality")
                    }
                    Operator::Distinct => Some("distinct"),
                    _ => None,
                };
                if let Some(name) = occurrence {
                    *self.occurrences.entry(name).or_default() += 1;
                }
                self.push(
                    form,
                    Kind::Apply {
                        operator,
                        arguments: arguments.into_boxed_slice(),
                    },
                    sort,
                )
            }
            Target::Constructor(id, ascription) => {
                if matches!(form.kind(), NodeKind::List(_)) {
                    *self.occurrences.entry("constructor").or_default() += 1;
                }
                let constructor = &self.environment.signature.constructors[id];
                arity(
                    form,
                    &constructor.name,
                    constructor.fields.len(),
                    Some(constructor.fields.len()),
                    arguments.len(),
                )?;
                let head = &self.environment.signature.heads[constructor.head];
                let mut parameters = vec![None; head.parameters.len()];
                if let Some(sort) = ascription {
                    if let SortKind::Instance {
                        head: actual,
                        arguments,
                    } = &self.sorts.nodes[sort]
                    {
                        if *actual != constructor.head {
                            return Err(error(
                                form,
                                ErrorKind::WrongConstructor {
                                    constructor: constructor.name.clone(),
                                    head: self.environment.signature.heads[*actual].name.clone(),
                                },
                            )
                            .into());
                        }
                        for (param, &sort) in parameters.iter_mut().zip(arguments.iter()) {
                            *param = Some(sort);
                        }
                    } else {
                        let expected = ExpectedSort::Datatype(constructor.head);
                        return Err(error(
                            form,
                            ErrorKind::SortMismatch {
                                expected,
                                found: sort,
                            },
                        )
                        .into());
                    }
                }
                for (field, &argument) in constructor.fields.iter().zip(&arguments) {
                    signature::infer(
                        form,
                        &field.sort,
                        self.nodes[argument].sort,
                        &mut parameters,
                        &mut self.sorts,
                        &mut self.meter,
                    )?;
                }
                let parameters = parameters
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(|| {
                        error(
                            form,
                            ErrorKind::AmbiguousConstructor(constructor.name.clone()),
                        )
                    })?;
                let sort = self.sorts.intern(
                    SortKind::Instance {
                        head: constructor.head,
                        arguments: parameters.into_boxed_slice(),
                    },
                    &mut self.meter,
                )?;
                self.push(
                    form,
                    Kind::Constructor {
                        constructor: id,
                        arguments: arguments.into_boxed_slice(),
                    },
                    sort,
                )
            }
            Target::Selector(constructor, field) => {
                self.access(form, constructor, Some(field), arguments)
            }
            Target::Tester(constructor) => self.access(form, constructor, None, arguments),
            Target::Function(id) => {
                let function = &self.environment.functions[id];
                arity(
                    form,
                    &function.name,
                    function.parameters.len(),
                    Some(function.parameters.len()),
                    arguments.len(),
                )?;
                for (&argument, &sort) in arguments.iter().zip(&function.parameters) {
                    self.expect(argument, sort)?;
                }
                if arguments.is_empty() {
                    self.push(form, Kind::Symbol(function.name.clone()), function.result)
                } else {
                    self.push(
                        form,
                        Kind::Function {
                            function: id,
                            arguments: arguments.into_boxed_slice(),
                        },
                        function.result,
                    )
                }
            }
            Target::Definition(id) => {
                let definition = &self.environment.definitions[id];
                arity(
                    form,
                    &definition.name,
                    definition.parameters.len(),
                    Some(definition.parameters.len()),
                    arguments.len(),
                )?;
                for (&argument, (_, sort)) in arguments.iter().zip(&definition.parameters) {
                    self.expect(argument, *sort)?;
                }
                let key = (id, arguments);
                if let Some(&id) = self.calls.get(&key) {
                    return Ok(id);
                }
                let sort = definition.body.nodes[definition.body.root].sort;
                let node = self.push(
                    form,
                    Kind::Call {
                        definition: id,
                        arguments: key.1.clone().into_boxed_slice(),
                    },
                    sort,
                )?;
                self.calls.insert(key, node);
                Ok(node)
            }
        }
    }

    fn access(
        &mut self,
        form: Node<'_>,
        constructor: usize,
        field: Option<usize>,
        arguments: Vec<Id>,
    ) -> Result<Id, Failure> {
        *self
            .occurrences
            .entry(if field.is_some() {
                "selector"
            } else {
                "tester"
            })
            .or_default() += 1;
        let declaration = &self.environment.signature.constructors[constructor];
        let name = field.map_or("tester", |field| declaration.fields[field].name.as_str());
        arity(form, name, 1, Some(1), arguments.len())?;
        let argument = arguments[0];
        let found = self.nodes[argument].sort;
        let parameters = match &self.sorts.nodes[found] {
            SortKind::Instance { head, arguments } if *head == declaration.head => {
                arguments.to_vec()
            }
            _ => {
                let expected = ExpectedSort::Datatype(declaration.head);
                return Err(error(form, ErrorKind::SortMismatch { expected, found }).into());
            }
        };
        if let Some(field) = field {
            let sort = signature::instantiate(
                &declaration.fields[field].sort,
                &parameters,
                &mut self.sorts,
                &mut self.meter,
            )?;
            self.push(
                form,
                Kind::Selector {
                    constructor,
                    field,
                    argument,
                },
                sort,
            )
        } else {
            self.push(
                form,
                Kind::Tester {
                    constructor,
                    argument,
                },
                BOOL,
            )
        }
    }

    fn expect(&mut self, id: Id, expected: Sort) -> Result<(), Failure> {
        self.meter.tick()?;
        let node = &self.nodes[id];
        if node.sort != expected {
            return Err(Error {
                span: node.span.clone(),
                kind: ErrorKind::SortMismatch {
                    expected: ExpectedSort::Exact(expected),
                    found: node.sort,
                },
            }
            .into());
        }
        Ok(())
    }

    fn restore(&mut self, previous: Vec<(String, Option<Id>)>) -> Result<(), Failure> {
        for (name, value) in previous {
            self.meter.tick()?;
            if let Some(value) = value {
                self.locals.insert(name, value);
            } else {
                self.locals.remove(&name);
            }
        }
        Ok(())
    }

    fn patterns<'a>(&mut self, form: Node<'a>, scrutinee: Id) -> Result<Vec<Pattern<'a>>, Failure> {
        let sort = self.nodes[scrutinee].sort;
        let (head, parameters) = match &self.sorts.nodes[sort] {
            SortKind::Instance { head, arguments } => (*head, arguments.to_vec()),
            _ => {
                return Err(Error {
                    span: self.nodes[scrutinee].span.clone(),
                    kind: ErrorKind::OutsideLogic {
                        form: "match scrutinee is not a datatype".into(),
                    },
                }
                .into())
            }
        };
        let cases = list(form)?;
        arity(form, "match cases", 1, None, cases.len())?;
        let mut prepared = Vec::new();
        let mut seen = HashSet::new();
        let mut catch_all = false;
        for case in cases {
            self.meter.tick()?;
            let pair = list(case)?;
            arity(case, "match case", 2, Some(2), pair.len())?;
            let pattern = pair[0];
            let (name, variables, application) = match pattern.kind() {
                NodeKind::Atom(token) => {
                    if token.kind() == TokenKind::Reserved && token.text() == "_" {
                        return Err(outside(pattern, "wildcard pattern (SMT-LIB 2.7)").into());
                    }
                    (pattern, Vec::new(), false)
                }
                NodeKind::List(_) => {
                    let mut parts = list(pattern)?;
                    arity(pattern, "constructor pattern", 1, None, parts.len())?;
                    (parts.remove(0), parts, true)
                }
            };
            let text = binder(name)?;
            let mut names = Vec::new();
            let constructor =
                if let Some(Symbol::Constructor(id)) = self.environment.symbols.get(text) {
                    let declaration = &self.environment.signature.constructors[*id];
                    if declaration.head != head {
                        return Err(error(
                            name,
                            ErrorKind::WrongConstructor {
                                constructor: text.into(),
                                head: self.environment.signature.heads[head].name.clone(),
                            },
                        )
                        .into());
                    }
                    if variables.len() != declaration.fields.len() {
                        return Err(error(
                            pattern,
                            ErrorKind::BinderCount {
                                constructor: text.into(),
                                expected: declaration.fields.len(),
                                actual: variables.len(),
                            },
                        )
                        .into());
                    }
                    let mut bound = HashSet::new();
                    for (variable, field) in variables.iter().zip(&declaration.fields) {
                        self.meter.tick()?;
                        if matches!(variable.kind(), NodeKind::List(_)) {
                            return Err(outside(*variable, "nested pattern").into());
                        }
                        if keyword(*variable, "_") {
                            return Err(outside(*variable, "wildcard pattern (SMT-LIB 2.7)").into());
                        }
                        let name = binder(*variable)?;
                        if !bound.insert(name) {
                            return Err(
                                error(*variable, ErrorKind::DuplicateBinder(name.into())).into()
                            );
                        }
                        let sort = signature::instantiate(
                            &field.sort,
                            &parameters,
                            &mut self.sorts,
                            &mut self.meter,
                        )?;
                        names.push((name.into(), sort));
                    }
                    seen.insert(*id);
                    *self.occurrences.entry("pattern constructor").or_default() += 1;
                    Some(*id)
                } else {
                    if application {
                        return Err(error(name, ErrorKind::UnknownSymbol(text.into())).into());
                    }
                    names.push((text.into(), sort));
                    catch_all = true;
                    None
                };
            prepared.push(Pattern {
                form: pattern,
                constructor,
                names,
                body: pair[1],
            });
        }
        if !catch_all {
            for &constructor in &self.environment.signature.heads[head].constructors {
                self.meter.tick()?;
                if !seen.contains(&constructor) {
                    return Err(error(
                        form,
                        ErrorKind::NonExhaustive(
                            self.environment.signature.constructors[constructor]
                                .name
                                .clone(),
                        ),
                    )
                    .into());
                }
            }
        }
        Ok(prepared)
    }
}

pub(crate) fn prepare(
    root: Node<'_>,
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<Prepared, Failure> {
    parameters(root, environment, &[], control, budget)
}

pub(crate) fn prepare_definition(
    root: Node<'_>,
    environment: &Environment,
    name: String,
    params: Vec<(String, Sort)>,
    result: Sort,
    control: &CheckControl,
    budget: usize,
) -> Result<Definition, Failure> {
    let body = parameters(root, environment, &params, control, budget)?;
    same_sort(root, result, body.nodes[body.root].sort)?;
    Ok(Definition {
        name,
        parameters: params,
        body,
    })
}

fn parameters(
    root: Node<'_>,
    environment: &Environment,
    parameters: &[(String, Sort)],
    control: &CheckControl,
    budget: usize,
) -> Result<Prepared, Failure> {
    let mut builder = Builder {
        environment,
        nodes: Vec::new(),
        sorts: environment.sorts.clone(),
        locals: HashMap::new(),
        constants: HashMap::new(),
        calls: HashMap::new(),
        booleans: [None; 2],
        meter: Meter::new(control, budget)?,
        binding_forms: 0,
        occurrences: BTreeMap::new(),
    };
    for (index, (name, sort)) in parameters.iter().enumerate() {
        if builder.locals.contains_key(name) {
            return Err(error(root, ErrorKind::DuplicateParameter(name.clone())).into());
        }
        let id = builder.push(root, Kind::Parameter(index), *sort)?;
        builder.locals.insert(name.clone(), id);
    }
    let mut pending = vec![Step::Visit(root)];
    let mut results = Vec::new();
    let mut cases = Vec::new();
    while let Some(step) = pending.pop() {
        builder.meter.tick()?;
        match step {
            Step::Visit(form) => match form.kind() {
                NodeKind::Atom(token) => {
                    if !matches!(
                        token.kind(),
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                    ) {
                        return Err(outside(form, token.text()).into());
                    }
                    results.push(builder.symbol(form, token.text())?);
                }
                NodeKind::List(_) => {
                    let items = list(form)?;
                    arity(form, "term", 1, None, items.len())?;
                    let special = atom(items[0]).filter(|name| keyword(items[0], name));
                    match special {
                        Some("let") => {
                            arity(form, "let", 3, Some(3), items.len())?;
                            let bindings = list(items[1])?;
                            arity(items[1], "let bindings", 1, None, bindings.len())?;
                            let mut names = Vec::new();
                            let mut values = Vec::new();
                            let mut seen = HashSet::new();
                            for binding in bindings {
                                builder.meter.tick()?;
                                let pair = list(binding)?;
                                arity(binding, "let binding", 2, Some(2), pair.len())?;
                                let name = binder(pair[0])?;
                                if !seen.insert(name) {
                                    return Err(error(
                                        pair[0],
                                        ErrorKind::DuplicateBinder(name.into()),
                                    )
                                    .into());
                                }
                                names.push(name.into());
                                values.push(pair[1]);
                            }
                            builder.binding_forms += 1;
                            pending.push(Step::Bind {
                                count: names.len(),
                                names,
                                body: items[2],
                            });
                            pending.extend(values.into_iter().rev().map(Step::Visit));
                        }
                        Some("match") => {
                            arity(form, "match", 3, Some(3), items.len())?;
                            pending.push(Step::MatchStart(form, items[2]));
                            pending.push(Step::Visit(items[1]));
                        }
                        Some("as") => {
                            let target = builder.target(form)?;
                            results.push(builder.apply(form, target, Vec::new())?);
                        }
                        Some("!") => {
                            arity(form, "annotation", 4, None, items.len())?;
                            pending.push(Step::Visit(items[1]));
                        }
                        _ => {
                            let target = builder.target(items[0])?;
                            pending.push(Step::Apply(form, target, items.len() - 1));
                            pending.extend(items.into_iter().skip(1).rev().map(Step::Visit));
                        }
                    }
                }
            },
            Step::Apply(form, target, count) => {
                let arguments = results.split_off(results.len() - count);
                results.push(builder.apply(form, target, arguments)?);
            }
            Step::Bind { names, count, body } => {
                let values = results.split_off(results.len() - count);
                let mut previous = Vec::new();
                for (name, value) in names.into_iter().zip(values) {
                    builder.meter.tick()?;
                    let old = builder.locals.insert(name.clone(), value);
                    previous.push((name, old));
                }
                pending.push(Step::Restore(previous));
                pending.push(Step::Visit(body));
            }
            Step::Restore(previous) => builder.restore(previous)?,
            Step::MatchStart(form, case_form) => {
                *builder.occurrences.entry("match").or_default() += 1;
                let scrutinee = results.pop().expect("match scrutinee");
                let patterns = builder.patterns(case_form, scrutinee)?;
                pending.push(Step::MatchFinish(form, scrutinee, patterns.len()));
                pending.extend(patterns.into_iter().rev().map(Step::Branch));
            }
            Step::Branch(pattern) => {
                let mut restore = Vec::new();
                let mut binders = Vec::new();
                for (name, sort) in pattern.names {
                    let id = builder.push(pattern.form, Kind::Bound(name.clone()), sort)?;
                    let old = builder.locals.insert(name.clone(), id);
                    restore.push((name, old));
                    binders.push(id);
                }
                pending.push(Step::BranchFinish {
                    form: pattern.form,
                    body: pattern.body,
                    constructor: pattern.constructor,
                    binders,
                    restore,
                });
                pending.push(Step::Visit(pattern.body));
            }
            Step::BranchFinish {
                form,
                body: body_form,
                constructor,
                binders,
                restore,
            } => {
                let body = results.pop().expect("branch body");
                builder.restore(restore)?;
                cases.push(Case {
                    constructor,
                    binders: binders.into_boxed_slice(),
                    body,
                    span: form.span(),
                    body_span: body_form.span(),
                });
            }
            Step::MatchFinish(form, scrutinee, count) => {
                let branches = cases.split_off(cases.len() - count);
                let sort = builder.nodes[branches[0].body].sort;
                for case in &branches {
                    builder.meter.tick()?;
                    let node = &builder.nodes[case.body];
                    if node.sort != sort {
                        return Err(Error {
                            span: case.body_span.clone(),
                            kind: ErrorKind::BranchSortMismatch {
                                expected: sort,
                                found: node.sort,
                            },
                        }
                        .into());
                    }
                }
                results.push(builder.push(
                    form,
                    Kind::Match {
                        scrutinee,
                        cases: branches.into_boxed_slice(),
                    },
                    sort,
                )?);
            }
        }
    }
    builder.meter.finish()?;
    let root = results.pop().expect("one term result");
    assert!(results.is_empty());
    Ok(Prepared {
        nodes: builder.nodes,
        sorts: builder.sorts,
        root,
        binding_forms: builder.binding_forms,
        occurrences: builder.occurrences,
    })
}
