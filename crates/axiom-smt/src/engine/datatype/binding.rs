use std::collections::BTreeMap;

use crate::certify::dt_eval as e;
use crate::check_control::CheckControl;
use crate::elaboration::dt_syntax::{Case, Environment, Kind, Operator, Prepared, SortKind};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::term::{Context, Declaration, Operator as Op, Sort, Term};

use super::print::Names;
use super::signature::Signature;

#[derive(Clone)]
pub(super) struct Source {
    pub(super) environment: Environment,
    pub(super) assertions: Vec<Prepared>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Operation {
    Bool(bool),
    Apply(Declaration),
    Not,
    And,
    Or,
    Xor,
    Implies,
    Equal,
    Distinct,
    Ite,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Node {
    operation: Operation,
    sort: Sort,
    arguments: Vec<usize>,
}

#[derive(Default)]
struct Vocabulary {
    nodes: Vec<Node>,
    ids: FxHashMap<Node, usize>,
    bool_sort: Option<Sort>,
}

impl Vocabulary {
    fn node(&mut self, operation: Operation, sort: Sort, arguments: Vec<usize>) -> usize {
        let node = Node {
            operation,
            sort,
            arguments,
        };
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.ids.insert(node, id);
        id
    }

    fn boolean(&mut self, operation: Operation, arguments: Vec<usize>) -> usize {
        self.node(
            operation,
            self.bool_sort.expect("bound Boolean sort"),
            arguments,
        )
    }

    fn actual(
        &mut self,
        context: &Context,
        roots: &[Term],
        control: &CheckControl,
        budget: usize,
    ) -> Result<(Vec<usize>, FxHashMap<usize, Term>), String> {
        let mut mapped = FxHashMap::default();
        let mut terms = FxHashMap::default();
        let mut pending: Vec<_> = roots.iter().map(|&t| (t, false)).collect();
        while let Some((term, ready)) = pending.pop() {
            control.poll().map_err(error)?;
            if mapped.contains_key(&term) {
                continue;
            }
            let view = context.term(term).map_err(error)?;
            let arguments: Vec<_> = view.arguments().collect();
            if !ready {
                pending.push((term, true));
                pending.extend(arguments.into_iter().map(|t| (t, false)));
                continue;
            }
            if mapped.len() >= budget {
                return Err("datatype binding node bound".into());
            }
            let operation = match view.operator {
                Op::BoolConst(b) => Operation::Bool(b),
                Op::Apply(d) => Operation::Apply(d),
                Op::Not => Operation::Not,
                Op::And => Operation::And,
                Op::Or => Operation::Or,
                Op::Xor => Operation::Xor,
                Op::Implies => Operation::Implies,
                Op::Equal => Operation::Equal,
                Op::Distinct => Operation::Distinct,
                Op::Ite => Operation::Ite,
                Op::BitVector(_) => return Err("datatype binding unexpected bit-vector".into()),
            };
            let id = self.node(
                operation,
                view.sort,
                arguments.iter().map(|t| mapped[t]).collect(),
            );
            mapped.insert(term, id);
            terms.insert(id, term);
        }
        Ok((roots.iter().map(|t| mapped[t]).collect(), terms))
    }
}

fn error(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

fn sort_name(context: &Context, sort: Sort) -> Result<String, String> {
    if sort == context.bool_sort() {
        return Ok("Bool".into());
    }
    Ok(context
        .sort_name(sort)
        .map_err(error)?
        .ok_or("unnamed datatype binding sort")?
        .into())
}

impl Source {
    fn sort(&self, sort: usize) -> String {
        match &self.environment.sorts.nodes[sort] {
            SortKind::Bool => "Bool".into(),
            SortKind::Declared(id) => self.environment.signature.declared_sorts[*id].clone(),
            SortKind::Instance { head, .. } => {
                format!("{}!{sort}", self.environment.signature.heads[*head].name)
            }
        }
    }

    fn constructor(&self, sort: usize, constructor: usize) -> String {
        format!(
            "{}!{sort}",
            self.environment.signature.constructors[constructor].name
        )
    }

    fn selector(&self, sort: usize, constructor: usize, field: usize) -> String {
        format!(
            "{}!{sort}!{constructor}",
            self.environment.signature.constructors[constructor].fields[field].name
        )
    }

    fn declarations(
        &self,
        context: &Context,
        signature: &Signature,
        control: &CheckControl,
        budget: usize,
    ) -> Result<Identities, String> {
        if context.storage_stats().live_sorts != self.environment.sorts.nodes.len() {
            return Err("datatype sort count differs".into());
        }
        let sorts: Vec<_> = (0..self.environment.sorts.nodes.len())
            .map(|i| {
                Sort::from_identity_key((
                    context.identity_key().0,
                    context.identity_key().1,
                    i as u32,
                ))
            })
            .collect();
        for (i, &sort) in sorts.iter().enumerate() {
            if sort_name(context, sort)? != self.sort(i) {
                return Err("datatype sort identity differs".into());
            }
        }
        let mut identities = Identities {
            sorts,
            constructors: FxHashMap::default(),
            selectors: FxHashMap::default(),
            testers: FxHashMap::default(),
            functions: Vec::new(),
            constants: FxHashMap::default(),
        };
        let mut next = 0u32;
        let mut sorts = self.environment.sorts.clone();
        let mut meter =
            crate::elaboration::dt_syntax::SolverMeter::new(control, budget).map_err(error)?;
        let mut instances = 0;
        for (sort, kind) in self.environment.sorts.nodes.iter().enumerate() {
            let SortKind::Instance { head, arguments } = kind else {
                continue;
            };
            let actual = signature
                .sorts
                .get(instances)
                .ok_or("missing bound datatype instance")?;
            instances += 1;
            if actual.sort != identities.sorts[sort] {
                return Err("datatype instance identity differs".into());
            }
            let constructors = &self.environment.signature.heads[*head].constructors;
            if actual.constructors.len() != constructors.len() {
                return Err("datatype constructor count differs".into());
            }
            for (&constructor, actual) in constructors.iter().zip(&actual.constructors) {
                control.poll().map_err(error)?;
                let expected = &self.environment.signature.constructors[constructor];
                let declaration = context.declaration(actual.declaration).map_err(error)?;
                if actual.declaration != context.declaration_at(next)
                    || declaration.name != self.constructor(sort, constructor)
                    || declaration.result != signature.sorts[instances - 1].sort
                    || declaration.arguments != actual.fields
                    || actual.fields.len() != expected.fields.len()
                    || actual.selectors.len() != expected.fields.len()
                {
                    return Err("datatype constructor declaration differs".into());
                }
                next += 1;
                identities
                    .constructors
                    .insert((sort, constructor), actual.declaration);
                if actual.tester != context.declaration_at(next) {
                    return Err("datatype tester identity differs".into());
                }
                next += 1;
                identities
                    .testers
                    .insert((sort, constructor), actual.tester);
                let tester = context.declaration(actual.tester).map_err(error)?;
                if tester.name != format!("is-{}!{sort}", expected.name)
                    || tester.arguments != [declaration.result]
                    || tester.result != context.bool_sort()
                {
                    return Err("datatype tester declaration differs".into());
                }
                for (field, expected) in expected.fields.iter().enumerate() {
                    let expected_sort = expected
                        .sort
                        .instantiate_for_solver(arguments, &mut sorts, &mut meter)
                        .map_err(error)?;
                    if actual.fields[field] != identities.sorts[expected_sort] {
                        return Err("datatype field sort differs".into());
                    }
                    if actual.selectors[field] != context.declaration_at(next) {
                        return Err("datatype selector identity differs".into());
                    }
                    next += 1;
                    identities
                        .selectors
                        .insert((sort, constructor, field), actual.selectors[field]);
                    let selector = context
                        .declaration(actual.selectors[field])
                        .map_err(error)?;
                    if selector.name != self.selector(sort, constructor, field)
                        || selector.arguments != [declaration.result]
                        || selector.result != actual.fields[field]
                    {
                        return Err("datatype selector field identity differs".into());
                    }
                }
            }
        }
        if instances != signature.sorts.len() {
            return Err("extra datatype instance".into());
        }
        for function in &self.environment.functions {
            let id = context.declaration_at(next);
            next += 1;
            let actual = context.declaration(id).map_err(error)?;
            let parameters: Vec<_> = function
                .parameters
                .iter()
                .map(|&s| identities.sorts[s])
                .collect();
            if actual.name != function.name
                || actual.arguments != parameters
                || actual.result != identities.sorts[function.result]
            {
                return Err("datatype function declaration differs".into());
            }
            identities.functions.push(id);
            if parameters.is_empty() {
                identities.constants.insert(function.name.clone(), id);
            }
        }
        if next as usize != context.storage_stats().live_declarations {
            return Err("datatype declaration count differs".into());
        }
        Ok(identities)
    }

    pub(super) fn check_names(
        &self,
        context: &Context,
        signature: &Signature,
        names: &Names,
        control: &CheckControl,
        budget: usize,
    ) -> Result<(), String> {
        use crate::elaboration::dt_syntax::{sort_text, symbol_text};

        let identities = self.declarations(context, signature, control, budget)?;
        let mut expected = Names::default();
        for (id, kind) in self.environment.sorts.nodes.iter().enumerate() {
            control.poll().map_err(error)?;
            expected.sort(
                identities.sorts[id],
                sort_text(id, &self.environment, control, budget).map_err(error)?,
                matches!(kind, SortKind::Declared(_)),
            );
            let SortKind::Instance { head, .. } = kind else {
                continue;
            };
            let head = &self.environment.signature.heads[*head];
            for &constructor in &head.constructors {
                let parsed = &self.environment.signature.constructors[constructor];
                expected.symbol(
                    identities.constructors[&(id, constructor)],
                    symbol_text(&parsed.name),
                    parsed.fields.is_empty() && !head.parameters.is_empty(),
                );
                for (field, parsed) in parsed.fields.iter().enumerate() {
                    expected.symbol(
                        identities.selectors[&(id, constructor, field)],
                        symbol_text(&parsed.name),
                        false,
                    );
                }
            }
        }
        for (parsed, &id) in self.environment.functions.iter().zip(&identities.functions) {
            expected.symbol(id, symbol_text(&parsed.name), false);
        }
        if names != &expected {
            return Err("datatype model names differ from parsed declarations".into());
        }
        Ok(())
    }

    pub(super) fn check(
        &self,
        context: &Context,
        signature: &Signature,
        assertions: &[Term],
        control: &CheckControl,
        budget: usize,
    ) -> Result<(), String> {
        self.bound(context, signature, assertions, control, budget)
            .map(|_| ())
    }

    fn bound(
        &self,
        context: &Context,
        signature: &Signature,
        assertions: &[Term],
        control: &CheckControl,
        budget: usize,
    ) -> Result<Bound, String> {
        let identities = self.declarations(context, signature, control, budget)?;
        let mut compiler = Compiler::new(self, identities, control, budget);
        let offset = self.environment.definitions.len();
        let mut roots = Vec::new();
        for (index, graph) in self.assertions.iter().enumerate() {
            roots.push(compiler.compile(offset + index, graph.root)?);
        }
        let expected_nodes = compiler.vocabulary.nodes.len();
        let (actual, terms) = compiler
            .vocabulary
            .actual(context, assertions, control, budget)?;
        if roots != actual {
            return Err("datatype parsed assertion binding differs".into());
        }
        Ok(Bound {
            vocabulary: compiler.vocabulary,
            roots,
            terms,
            expected_nodes,
        })
    }

    pub(super) fn evaluate(
        &self,
        input: &super::Input,
        export: &super::evaluate::Export,
        control: &CheckControl,
        budget: usize,
    ) -> Result<(), String> {
        let bound = self.bound(
            &input.context,
            &input.signature,
            &input.original_assertions,
            control,
            budget,
        )?;
        let symbols = &export.symbols;
        let mut builder = e::TermBuilder::new(&symbols.declarations, control);
        let mut reachable = FxHashSet::default();
        let mut pending = bound.roots.clone();
        while let Some(id) = pending.pop() {
            if reachable.insert(id) {
                pending.extend(&bound.vocabulary.nodes[id].arguments);
            }
        }
        let mut values = FxHashMap::default();
        for (id, node) in bound
            .vocabulary
            .nodes
            .iter()
            .take(bound.expected_nodes)
            .enumerate()
        {
            control.poll().map_err(error)?;
            if !reachable.contains(&id) {
                continue;
            }
            let args: Vec<_> = node.arguments.iter().map(|i| values[i]).collect();
            let value = match &node.operation {
                Operation::Bool(b) => builder.bool(*b),
                Operation::Not => builder.not(args[0]),
                Operation::And => builder.and(&args),
                Operation::Or => builder.or(&args),
                Operation::Xor => builder.xor(args[0], args[1]),
                Operation::Implies => builder.implies(args[0], args[1]),
                Operation::Equal => builder.eq(args[0], args[1]),
                Operation::Distinct => builder.distinct(&args),
                Operation::Ite => builder.ite(args[0], args[1], args[2]),
                Operation::Apply(_) => {
                    let term = *bound.terms.get(&id).ok_or("unbound evaluator symbol")?;
                    let Op::Apply(declaration) = input.context.term(term).map_err(error)?.operator
                    else {
                        return Err("bound evaluator symbol differs".into());
                    };
                    if let Some(&ctor) = symbols.ctors.get(&declaration) {
                        builder.ctor(ctor, &args)
                    } else if let Some(&tester) = symbols.testers.get(&declaration) {
                        builder.test(tester, args[0])
                    } else if let Some(&selector) = symbols.selectors.get(&declaration) {
                        builder.select(selector, args[0])
                    } else if args.is_empty() {
                        builder.constant(
                            *symbols
                                .constants
                                .get(&term)
                                .ok_or("unbound evaluator constant")?,
                        )
                    } else {
                        builder.apply(
                            *symbols
                                .functions
                                .get(&declaration)
                                .ok_or("unbound evaluator function")?,
                            &args,
                        )
                    }
                }
            }
            .map_err(error)?;
            values.insert(id, value);
        }
        let assertions: Vec<_> = bound.roots.iter().map(|i| values[i]).collect();
        e::DtEvaluator::new(
            &symbols.declarations,
            &builder.finish(),
            &export.model,
            control,
            budget,
        )
        .run(&assertions)
        .map_err(error)
    }
}

struct Identities {
    sorts: Vec<Sort>,
    constructors: FxHashMap<(usize, usize), Declaration>,
    selectors: FxHashMap<(usize, usize, usize), Declaration>,
    testers: FxHashMap<(usize, usize), Declaration>,
    functions: Vec<Declaration>,
    constants: FxHashMap<String, Declaration>,
}

struct Bound {
    vocabulary: Vocabulary,
    roots: Vec<usize>,
    terms: FxHashMap<usize, Term>,
    expected_nodes: usize,
}

#[derive(Clone, Default, Eq, Hash, PartialEq)]
struct Scope {
    parameters: Vec<usize>,
    binders: BTreeMap<usize, usize>,
}

type Key = (usize, usize, usize);

enum Work {
    Read(Key),
    Apply(Key, Kind, usize),
    Call(Key, usize, usize),
    Alias(Key),
    Match(Key, Box<[Case]>),
    Cases(Key, Vec<Option<usize>>),
}

struct Compiler<'a> {
    graphs: Vec<&'a Prepared>,
    vocabulary: Vocabulary,
    identities: Identities,
    scopes: Vec<Scope>,
    scope_ids: FxHashMap<Scope, usize>,
    memo: FxHashMap<Key, usize>,
    control: &'a CheckControl,
    budget: usize,
}

impl<'a> Compiler<'a> {
    fn new(
        source: &'a Source,
        identities: Identities,
        control: &'a CheckControl,
        budget: usize,
    ) -> Self {
        Self {
            graphs: source
                .environment
                .definitions
                .iter()
                .map(|d| &d.body)
                .chain(&source.assertions)
                .collect(),
            vocabulary: Vocabulary {
                bool_sort: Some(identities.sorts[0]),
                ..Vocabulary::default()
            },
            identities,
            scopes: vec![Scope::default()],
            scope_ids: [(Scope::default(), 0)].into_iter().collect(),
            memo: FxHashMap::default(),
            control,
            budget,
        }
    }

    fn scope(&mut self, scope: Scope) -> usize {
        if let Some(&id) = self.scope_ids.get(&scope) {
            return id;
        }
        let id = self.scopes.len();
        self.scopes.push(scope.clone());
        self.scope_ids.insert(scope, id);
        id
    }

    fn compile(&mut self, graph: usize, root: usize) -> Result<usize, String> {
        let mut pending = vec![Work::Read((graph, root, 0))];
        let mut results = Vec::new();
        while let Some(work) = pending.pop() {
            self.control.poll().map_err(error)?;
            if self.memo.len() >= self.budget {
                return Err("datatype source binding bound".into());
            }
            let (key, result) = match work {
                Work::Read(key @ (graph, node, scope)) => {
                    if let Some(&id) = self.memo.get(&key) {
                        results.push(id);
                        continue;
                    }
                    let prepared = &self.graphs[graph].nodes[node];
                    let sort = self.identities.sorts[prepared.sort];
                    match &prepared.kind {
                        Kind::Boolean(b) => {
                            (key, self.vocabulary.boolean(Operation::Bool(*b), vec![]))
                        }
                        Kind::Symbol(name) => (
                            key,
                            self.vocabulary.node(
                                Operation::Apply(
                                    *self
                                        .identities
                                        .constants
                                        .get(name)
                                        .ok_or("unbound source constant")?,
                                ),
                                sort,
                                vec![],
                            ),
                        ),
                        Kind::Parameter(index) => (
                            key,
                            *self.scopes[scope]
                                .parameters
                                .get(*index)
                                .ok_or("unbound source parameter")?,
                        ),
                        Kind::Bound(_) => (
                            key,
                            *self.scopes[scope]
                                .binders
                                .get(&node)
                                .ok_or("unbound source match binder")?,
                        ),
                        kind => {
                            match kind {
                                Kind::Apply { arguments, .. }
                                | Kind::Constructor { arguments, .. }
                                | Kind::Function { arguments, .. } => {
                                    pending.push(Work::Apply(key, kind.clone(), arguments.len()));
                                    pending.extend(
                                        arguments
                                            .iter()
                                            .rev()
                                            .map(|&n| Work::Read((graph, n, scope))),
                                    );
                                }
                                Kind::Selector { argument, .. } | Kind::Tester { argument, .. } => {
                                    pending.push(Work::Apply(key, kind.clone(), 1));
                                    pending.push(Work::Read((graph, *argument, scope)));
                                }
                                Kind::Call {
                                    definition,
                                    arguments,
                                } => {
                                    pending.push(Work::Call(key, *definition, arguments.len()));
                                    pending.extend(
                                        arguments
                                            .iter()
                                            .rev()
                                            .map(|&n| Work::Read((graph, n, scope))),
                                    );
                                }
                                Kind::Match { scrutinee, cases } => {
                                    pending.push(Work::Match(key, cases.clone()));
                                    pending.push(Work::Read((graph, *scrutinee, scope)));
                                }
                                _ => unreachable!(),
                            }
                            continue;
                        }
                    }
                }
                Work::Apply(key @ (graph, node, _), kind, count) => {
                    let arguments = results.split_off(results.len() - count);
                    let sort = self.graphs[graph].nodes[node].sort;
                    let operation = match kind {
                        Kind::Apply { operator, .. } => {
                            let id = self.core(operator, arguments);
                            self.memo.insert(key, id);
                            results.push(id);
                            continue;
                        }
                        Kind::Constructor { constructor, .. } => {
                            Operation::Apply(self.identities.constructors[&(sort, constructor)])
                        }
                        Kind::Selector {
                            constructor,
                            field,
                            argument,
                        } => Operation::Apply(
                            self.identities.selectors
                                [&(self.graphs[graph].nodes[argument].sort, constructor, field)],
                        ),
                        Kind::Tester {
                            constructor,
                            argument,
                        } => Operation::Apply(
                            self.identities.testers
                                [&(self.graphs[graph].nodes[argument].sort, constructor)],
                        ),
                        Kind::Function { function, .. } => {
                            Operation::Apply(self.identities.functions[function])
                        }
                        _ => unreachable!(),
                    };
                    (
                        key,
                        self.vocabulary
                            .node(operation, self.identities.sorts[sort], arguments),
                    )
                }
                Work::Call(key, definition, count) => {
                    let parameters = results.split_off(results.len() - count);
                    let scope = self.scope(Scope {
                        parameters,
                        binders: BTreeMap::new(),
                    });
                    pending.push(Work::Alias(key));
                    pending.push(Work::Read((
                        definition,
                        self.graphs[definition].root,
                        scope,
                    )));
                    continue;
                }
                Work::Alias(key) => (key, results.pop().ok_or("source alias result")?),
                Work::Match(key @ (graph, node, scope), cases) => {
                    let scrutinee = results.pop().ok_or("source match value")?;
                    let Kind::Match {
                        scrutinee: source, ..
                    } = self.graphs[graph].nodes[node].kind
                    else {
                        unreachable!()
                    };
                    let sort = self.graphs[graph].nodes[source].sort;
                    let mut tests = Vec::new();
                    let mut branches = Vec::new();
                    for case in cases {
                        let mut frame = self.scopes[scope].clone();
                        let test = if let Some(constructor) = case.constructor {
                            for (field, &binder) in case.binders.iter().enumerate() {
                                let value = self.vocabulary.node(
                                    Operation::Apply(
                                        self.identities.selectors[&(sort, constructor, field)],
                                    ),
                                    self.identities.sorts[self.graphs[graph].nodes[binder].sort],
                                    vec![scrutinee],
                                );
                                frame.binders.insert(binder, value);
                            }
                            Some(self.vocabulary.boolean(
                                Operation::Apply(self.identities.testers[&(sort, constructor)]),
                                vec![scrutinee],
                            ))
                        } else {
                            for &binder in &case.binders {
                                frame.binders.insert(binder, scrutinee);
                            }
                            None
                        };
                        tests.push(test);
                        let frame = self.scope(frame);
                        branches.push(Work::Read((graph, case.body, frame)));
                    }
                    pending.push(Work::Cases(key, tests));
                    pending.extend(branches.into_iter().rev());
                    continue;
                }
                Work::Cases(key @ (graph, node, _), tests) => {
                    let bodies = results.split_off(results.len() - tests.len());
                    let mut result = *bodies.last().ok_or("source match cases")?;
                    for (&test, &body) in tests.iter().zip(&bodies).rev().skip(1) {
                        result = match test {
                            Some(test) => self.vocabulary.node(
                                Operation::Ite,
                                self.identities.sorts[self.graphs[graph].nodes[node].sort],
                                vec![test, body, result],
                            ),
                            None => body,
                        };
                    }
                    (key, result)
                }
            };
            self.memo.insert(key, result);
            results.push(result);
        }
        results.pop().ok_or("source assertion result".into())
    }

    fn core(&mut self, operator: Operator, arguments: Vec<usize>) -> usize {
        let vocabulary = &mut self.vocabulary;
        match operator {
            Operator::Not => vocabulary.boolean(Operation::Not, arguments),
            Operator::And => vocabulary.boolean(Operation::And, arguments),
            Operator::Or => vocabulary.boolean(Operation::Or, arguments),
            Operator::Distinct => vocabulary.boolean(Operation::Distinct, arguments),
            Operator::Ite => vocabulary.node(
                Operation::Ite,
                vocabulary.nodes[arguments[1]].sort,
                arguments,
            ),
            Operator::Equal => {
                let pairs: Vec<_> = arguments
                    .windows(2)
                    .map(|p| vocabulary.boolean(Operation::Equal, p.to_vec()))
                    .collect();
                if pairs.len() == 1 {
                    pairs[0]
                } else {
                    vocabulary.boolean(Operation::And, pairs)
                }
            }
            Operator::Xor => arguments[1..].iter().fold(arguments[0], |left, &right| {
                vocabulary.boolean(Operation::Xor, vec![left, right])
            }),
            Operator::Implies => arguments[..arguments.len() - 1]
                .iter()
                .rev()
                .fold(*arguments.last().unwrap(), |right, &left| {
                    vocabulary.boolean(Operation::Implies, vec![left, right])
                }),
        }
    }
}
