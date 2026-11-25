use std::rc::Rc;

use std::collections::{BTreeMap, HashMap};

use crate::check_control::CheckControl;
use crate::elaboration::dt_syntax::{
    prepare_term, sort_text, symbol_text, Case, Environment, Kind, Operator, Prepared,
    SolverCommands, SolverMeter as Meter, SortKind,
};
use crate::engine::datatype::print::Names;
use crate::engine::datatype::signature::{
    Constructor, DatatypeSort, DeclaredConstructor, DeclaredSort, Signature,
};
use crate::query::CheckLimits;
use crate::reader::{FormReader, Node, ReadOutcome};
use crate::term::{Context, Declaration, Sort, Term};

pub(crate) struct Input {
    pub(super) source: Rc<super::binding::Source>,
    pub(crate) context: Context,
    pub(crate) signature: Signature,
    /// Each datatype sort's declared constructors, in the signature's sort order.
    pub(crate) declared: Vec<DeclaredSort>,
    pub(crate) assertions: Vec<Term>,
    pub(crate) status: String,
    /// The source spelling of the context's sorts and symbols, for printing a model.
    pub(crate) names: Names,
}

pub(crate) fn source(text: &str) -> Result<Input, String> {
    let control = CheckControl::new(&CheckLimits::default());
    source_controlled(text, &control, usize::MAX)
}

pub(crate) fn source_controlled(
    text: &str,
    control: &CheckControl,
    budget: usize,
) -> Result<Input, String> {
    let mut reader = FormReader::new("datatype.smt2");
    reader.feed(text.as_bytes()).map_err(|e| format!("{e:?}"))?;
    reader.finish();
    let mut script = Script::default();
    loop {
        control.poll().map_err(|e| format!("{e:?}"))?;
        match reader.next_form().map_err(|e| format!("{e:?}"))? {
            ReadOutcome::Item(form) => script.command(form, control, budget)?,
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => return Err("Incomplete datatype source".into()),
        }
    }
    script.into_input(control, budget)
}

/// A datatype script read one command at a time: the declarations and the prepared assertions so
/// far, from which every check builds its input.
#[derive(Default)]
pub(crate) struct Script {
    environment: Environment,
    commands: SolverCommands,
    graphs: Vec<Prepared>,
}

impl Script {
    /// Reads one command of the script.
    pub(crate) fn command(
        &mut self,
        form: Node<'_>,
        control: &CheckControl,
        budget: usize,
    ) -> Result<(), String> {
        if let Some(graph) = self
            .commands
            .form(form, &mut self.environment, control, budget)
            .map_err(|e| format!("{e:?}"))?
        {
            self.graphs.push(graph);
        }
        Ok(())
    }

    /// The input of a check of the script so far; the script reads on afterwards.
    pub(crate) fn input(&self, control: &CheckControl, budget: usize) -> Result<Input, String> {
        let status = self.commands.status().to_owned();
        translate(
            self.environment.clone(),
            &self.graphs,
            status,
            control,
            budget,
        )
    }

    /// The input of the script so far with `terms` translated after its assertions, and the
    /// translated terms.
    pub(crate) fn with_terms(
        &self,
        terms: &[Node<'_>],
        control: &CheckControl,
        budget: usize,
    ) -> Result<(Input, Vec<Term>), String> {
        let mut environment = self.environment.clone();
        let mut graphs = self.graphs.clone();
        for &term in terms {
            let graph =
                prepare_term(term, &environment, control, budget).map_err(|e| format!("{e:?}"))?;
            environment.sorts = graph.sorts.clone();
            graphs.push(graph);
        }
        let status = self.commands.status().to_owned();
        let mut input = translate(environment, &graphs, status, control, budget)?;
        let values = input.assertions.split_off(self.graphs.len());
        Ok((input, values))
    }

    fn into_input(self, control: &CheckControl, budget: usize) -> Result<Input, String> {
        let status = self.commands.into_status();
        translate(self.environment, &self.graphs, status, control, budget)
    }
}

/// Declares the script's sorts and functions in a fresh term context and translates its
/// assertions.
fn translate(
    mut environment: Environment,
    graphs: &[Prepared],
    status: String,
    control: &CheckControl,
    budget: usize,
) -> Result<Input, String> {
    let mut context = Context::try_new().map_err(|e| format!("{e:?}"))?;
    let (signature, sort_map, constructors, mut names) =
        declarations(&mut context, &mut environment, control, budget)?;
    let source = Rc::new(super::binding::Source {
        environment: environment.clone(),
        assertions: graphs.to_vec(),
    });
    let declared = declared_sorts(&environment, &sort_map, control)?;
    let functions: Vec<_> = environment
        .functions
        .iter()
        .map(|function| {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let arguments: Vec<_> = function.parameters.iter().map(|&s| sort_map[s]).collect();
            context
                .declare(&function.name, &arguments, sort_map[function.result])
                .map_err(|e| format!("{e:?}"))
        })
        .collect::<Result<_, _>>()?;
    for (function, &declaration) in environment.functions.iter().zip(&functions) {
        names.symbol(declaration, symbol_text(&function.name), false);
    }
    let constants = environment
        .functions
        .iter()
        .enumerate()
        .filter(|(_, function)| function.parameters.is_empty())
        .map(|(index, function)| (function.name.as_str(), functions[index]))
        .collect();
    let definition_count = environment.definitions.len();
    let all_graphs: Vec<_> = environment
        .definitions
        .iter()
        .map(|definition| &definition.body)
        .chain(graphs.iter())
        .collect();
    let mut translator = Translator {
        context: &mut context,
        signature: &signature,
        sort_map: &sort_map,
        constructors: &constructors,
        functions: &functions,
        constants,
        graphs: all_graphs,
        scopes: vec![Scope::default()],
        scope_ids: HashMap::from([(Scope::default(), 0)]),
        memo: HashMap::new(),
        control,
        budget,
    };
    let mut assertions = Vec::with_capacity(graphs.len());
    for (index, graph) in graphs.iter().enumerate() {
        assertions.push(translator.translate(definition_count + index, graph.root)?);
    }
    control.poll().map_err(|e| format!("{e:?}"))?;
    let input = Input {
        source,
        context,
        signature,
        declared,
        assertions,
        status,
        names,
    };
    input.source.check(
        &input.context,
        &input.signature,
        &input.assertions,
        control,
        budget,
    )?;
    input.source.check_names(
        &input.context,
        &input.signature,
        &input.names,
        control,
        budget,
    )?;
    Ok(input)
}

type ConstructorMap = HashMap<(usize, usize), (usize, usize)>;

/// Each datatype sort's constructors, read from the parsed declaration of its head rather than from
/// the signature, in the same sort order.
fn declared_sorts(
    environment: &Environment,
    sort_map: &[Sort],
    control: &CheckControl,
) -> Result<Vec<DeclaredSort>, String> {
    let mut declared = Vec::new();
    for (node, kind) in environment.sorts.nodes.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if let SortKind::Instance { head, .. } = kind {
            let constructors = environment.signature.heads[*head]
                .constructors
                .iter()
                .map(|&constructor| {
                    let constructor = &environment.signature.constructors[constructor];
                    DeclaredConstructor {
                        name: format!("{}!{node}", constructor.name),
                        fields: constructor.fields.len(),
                    }
                })
                .collect();
            declared.push(DeclaredSort {
                sort: sort_map[node],
                constructors,
            });
        }
    }
    Ok(declared)
}

fn declarations(
    context: &mut Context,
    environment: &mut Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<(Signature, Vec<Sort>, ConstructorMap, Names), String> {
    let mut meter = Meter::new(control, budget).map_err(|e| format!("{e:?}"))?;
    for id in 0..environment.signature.declared_sorts.len() {
        environment
            .sorts
            .intern_for_solver(SortKind::Declared(id), &mut meter)
            .map_err(|e| format!("{e:?}"))?;
    }
    for (head, declaration) in environment.signature.heads.iter().enumerate() {
        if declaration.parameters.is_empty() {
            environment
                .sorts
                .intern_for_solver(
                    SortKind::Instance {
                        head,
                        arguments: Box::new([]),
                    },
                    &mut meter,
                )
                .map_err(|e| format!("{e:?}"))?;
        }
    }
    let mut instances = Vec::new();
    let mut index = 0;
    while index < environment.sorts.nodes.len() {
        meter.tick().map_err(|e| format!("{e:?}"))?;
        if let SortKind::Instance { head, arguments } = environment.sorts.nodes[index].clone() {
            let mut constructors = Vec::new();
            for &constructor in &environment.signature.heads[head].constructors {
                let mut fields = Vec::new();
                for field in &environment.signature.constructors[constructor].fields {
                    fields.push(
                        field
                            .sort
                            .instantiate_for_solver(&arguments, &mut environment.sorts, &mut meter)
                            .map_err(|e| format!("{e:?}"))?,
                    );
                }
                constructors.push((constructor, fields));
            }
            instances.push((index, constructors));
        }
        index += 1;
    }
    let mut sort_map = Vec::with_capacity(environment.sorts.nodes.len());
    let mut names = Names::default();
    for (index, kind) in environment.sorts.nodes.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let sort = match kind {
            SortKind::Bool => context.bool_sort(),
            SortKind::Declared(id) => context
                .fresh_sort(&environment.signature.declared_sorts[*id])
                .map_err(|e| format!("{e:?}"))?,
            SortKind::Instance { head, .. } => context
                .fresh_sort(format!(
                    "{}!{index}",
                    environment.signature.heads[*head].name
                ))
                .map_err(|e| format!("{e:?}"))?,
        };
        sort_map.push(sort);
        names.sort(
            sort,
            sort_text(index, environment, control, budget).map_err(|e| format!("{e:?}"))?,
            matches!(kind, SortKind::Declared(_)),
        );
    }
    let mut signature = Signature::default();
    let mut constructor_map = HashMap::new();
    for (sort, constructors) in instances {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let instance_index = signature.sorts.len();
        let mut built = Vec::new();
        for (source_constructor, fields) in constructors {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let constructor = &environment.signature.constructors[source_constructor];
            let fields: Vec<_> = fields.into_iter().map(|s| sort_map[s]).collect();
            let declaration = context
                .declare(
                    format!("{}!{sort}", constructor.name),
                    &fields,
                    sort_map[sort],
                )
                .map_err(|e| format!("{e:?}"))?;
            let parametric = !environment.signature.heads[constructor.head]
                .parameters
                .is_empty();
            names.symbol(
                declaration,
                symbol_text(&constructor.name),
                fields.is_empty() && parametric,
            );
            let tester = context
                .declare(
                    format!("is-{}!{sort}", constructor.name),
                    &[sort_map[sort]],
                    context.bool_sort(),
                )
                .map_err(|e| format!("{e:?}"))?;
            let mut selectors = Vec::new();
            for (field, &result) in constructor.fields.iter().zip(&fields) {
                let selector = context
                    .declare(
                        format!("{}!{sort}!{source_constructor}", field.name),
                        &[sort_map[sort]],
                        result,
                    )
                    .map_err(|e| format!("{e:?}"))?;
                names.symbol(selector, symbol_text(&field.name), false);
                selectors.push(selector);
            }
            constructor_map.insert((sort, source_constructor), (instance_index, built.len()));
            built.push(Constructor {
                declaration,
                tester,
                selectors,
                fields,
                finite: false,
            });
        }
        signature.sorts.push(DatatypeSort {
            sort: sort_map[sort],
            constructors: built,
            finite: false,
        });
    }
    signature.classify(context.bool_sort());
    meter.finish().map_err(|e| format!("{e:?}"))?;
    Ok((signature, sort_map, constructor_map, names))
}

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
struct Scope {
    parameters: Vec<Term>,
    bound: BTreeMap<usize, Term>,
}

type Key = (usize, usize, usize);

enum Step {
    Visit(Key),
    Apply(Key, Kind, usize),
    Call(Key, usize, usize),
    Alias(Key),
    Match(Key, Box<[Case]>),
    MatchFinish(Key, Vec<Option<Term>>),
}

struct Translator<'a> {
    context: &'a mut Context,
    signature: &'a Signature,
    sort_map: &'a [Sort],
    constructors: &'a ConstructorMap,
    functions: &'a [Declaration],
    constants: HashMap<&'a str, Declaration>,
    graphs: Vec<&'a Prepared>,
    scopes: Vec<Scope>,
    scope_ids: HashMap<Scope, usize>,
    memo: HashMap<Key, Term>,
    control: &'a CheckControl,
    budget: usize,
}

impl Translator<'_> {
    fn scope(&mut self, scope: Scope) -> usize {
        if let Some(&id) = self.scope_ids.get(&scope) {
            return id;
        }
        let id = self.scopes.len();
        self.scopes.push(scope.clone());
        self.scope_ids.insert(scope, id);
        id
    }

    fn constructor(&self, sort: usize, constructor: usize) -> Result<&Constructor, String> {
        let &(instance, local) = self
            .constructors
            .get(&(sort, constructor))
            .ok_or_else(|| "Missing concrete constructor".to_string())?;
        Ok(&self.signature.sorts[instance].constructors[local])
    }

    fn translate(&mut self, graph: usize, root: usize) -> Result<Term, String> {
        let mut pending = vec![Step::Visit((graph, root, 0))];
        let mut results = Vec::new();
        while let Some(step) = pending.pop() {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            if self.context.storage_stats().live_terms > self.budget {
                return Err(format!("Datatype translation bound {}", self.budget));
            }
            let (key, result) = match step {
                Step::Visit(key @ (graph, node, scope)) => {
                    if let Some(&term) = self.memo.get(&key) {
                        results.push(term);
                        continue;
                    }
                    let kind = self.graphs[graph].nodes[node].kind.clone();
                    let direct = match &kind {
                        Kind::Boolean(value) => Some(
                            self.context
                                .bool_const(*value)
                                .map_err(|e| format!("{e:?}"))?,
                        ),
                        Kind::Symbol(name) => {
                            let declaration = *self
                                .constants
                                .get(name.as_str())
                                .ok_or_else(|| format!("Missing constant {name}"))?;
                            Some(
                                self.context
                                    .apply(declaration, &[])
                                    .map_err(|e| format!("{e:?}"))?,
                            )
                        }
                        Kind::Parameter(index) => Some(
                            *self.scopes[scope]
                                .parameters
                                .get(*index)
                                .ok_or_else(|| "Unbound definition parameter".to_string())?,
                        ),
                        Kind::Bound(_) => Some(
                            *self.scopes[scope]
                                .bound
                                .get(&node)
                                .ok_or_else(|| "Unbound match variable".to_string())?,
                        ),
                        _ => None,
                    };
                    if let Some(term) = direct {
                        (key, term)
                    } else {
                        match kind {
                            Kind::Apply { ref arguments, .. }
                            | Kind::Constructor { ref arguments, .. }
                            | Kind::Function { ref arguments, .. } => {
                                let children = arguments.to_vec();
                                pending.push(Step::Apply(key, kind, children.len()));
                                pending.extend(
                                    children
                                        .into_iter()
                                        .rev()
                                        .map(|id| Step::Visit((graph, id, scope))),
                                );
                            }
                            Kind::Selector { argument, .. } | Kind::Tester { argument, .. } => {
                                pending.push(Step::Apply(key, kind, 1));
                                pending.push(Step::Visit((graph, argument, scope)));
                            }
                            Kind::Call {
                                definition,
                                arguments,
                            } => {
                                pending.push(Step::Call(key, definition, arguments.len()));
                                pending.extend(
                                    arguments
                                        .into_vec()
                                        .into_iter()
                                        .rev()
                                        .map(|id| Step::Visit((graph, id, scope))),
                                );
                            }
                            Kind::Match { scrutinee, cases } => {
                                pending.push(Step::Match(key, cases));
                                pending.push(Step::Visit((graph, scrutinee, scope)));
                            }
                            _ => unreachable!(),
                        }
                        continue;
                    }
                }
                Step::Apply(key @ (graph, node, _), kind, count) => {
                    let arguments = results.split_off(results.len() - count);
                    let sort = self.graphs[graph].nodes[node].sort;
                    let result = match kind {
                        Kind::Apply { operator, .. } => core(self.context, operator, &arguments)?,
                        Kind::Constructor { constructor, .. } => {
                            let declaration = self.constructor(sort, constructor)?.declaration;
                            self.context
                                .apply(declaration, &arguments)
                                .map_err(|e| format!("{e:?}"))?
                        }
                        Kind::Selector {
                            constructor,
                            field,
                            argument,
                        } => {
                            let sort = self.graphs[graph].nodes[argument].sort;
                            let declaration = self.constructor(sort, constructor)?.selectors[field];
                            self.context
                                .apply(declaration, &arguments)
                                .map_err(|e| format!("{e:?}"))?
                        }
                        Kind::Tester {
                            constructor,
                            argument,
                        } => {
                            let sort = self.graphs[graph].nodes[argument].sort;
                            let declaration = self.constructor(sort, constructor)?.tester;
                            self.context
                                .apply(declaration, &arguments)
                                .map_err(|e| format!("{e:?}"))?
                        }
                        Kind::Function { function, .. } => self
                            .context
                            .apply(self.functions[function], &arguments)
                            .map_err(|e| format!("{e:?}"))?,
                        _ => unreachable!(),
                    };
                    if self
                        .context
                        .term_sort(result)
                        .map_err(|e| format!("{e:?}"))?
                        != self.sort_map[sort]
                    {
                        return Err("Datatype translation changed a result sort".into());
                    }
                    (key, result)
                }
                Step::Call(key, definition, count) => {
                    let parameters = results.split_off(results.len() - count);
                    let scope = self.scope(Scope {
                        parameters,
                        bound: BTreeMap::new(),
                    });
                    let root = self.graphs[definition].root;
                    pending.push(Step::Alias(key));
                    pending.push(Step::Visit((definition, root, scope)));
                    continue;
                }
                Step::Alias(key) => (key, results.pop().expect("translated definition")),
                Step::Match(key @ (graph, _, scope), cases) => {
                    let scrutinee = results.pop().expect("translated scrutinee");
                    let sort = self
                        .context
                        .term_sort(scrutinee)
                        .map_err(|e| format!("{e:?}"))?;
                    let source_sort = self
                        .sort_map
                        .iter()
                        .position(|&s| s == sort)
                        .expect("mapped sort");
                    let mut testers = Vec::new();
                    let mut branches = Vec::new();
                    for case in cases {
                        let mut branch_scope = self.scopes[scope].clone();
                        let tester = if let Some(constructor) = case.constructor {
                            let constructor = self.constructor(source_sort, constructor)?.clone();
                            for (&binder, &selector) in
                                case.binders.iter().zip(&constructor.selectors)
                            {
                                let value = self
                                    .context
                                    .apply(selector, &[scrutinee])
                                    .map_err(|e| format!("{e:?}"))?;
                                branch_scope.bound.insert(binder, value);
                            }
                            Some(
                                self.context
                                    .apply(constructor.tester, &[scrutinee])
                                    .map_err(|e| format!("{e:?}"))?,
                            )
                        } else {
                            for &binder in &case.binders {
                                branch_scope.bound.insert(binder, scrutinee);
                            }
                            None
                        };
                        testers.push(tester);
                        let branch_scope = self.scope(branch_scope);
                        branches.push((graph, case.body, branch_scope));
                    }
                    pending.push(Step::MatchFinish(key, testers));
                    pending.extend(branches.into_iter().rev().map(Step::Visit));
                    continue;
                }
                Step::MatchFinish(key, testers) => {
                    let bodies = results.split_off(results.len() - testers.len());
                    let mut result = *bodies.last().expect("nonempty match");
                    for (&tester, &body) in testers.iter().zip(&bodies).rev().skip(1) {
                        result = if let Some(tester) = tester {
                            self.context
                                .ite(tester, body, result)
                                .map_err(|e| format!("{e:?}"))?
                        } else {
                            body
                        };
                    }
                    (key, result)
                }
            };
            self.memo.insert(key, result);
            results.push(result);
        }
        self.control.poll().map_err(|e| format!("{e:?}"))?;
        if self.context.storage_stats().live_terms > self.budget {
            return Err(format!("Datatype translation bound {}", self.budget));
        }
        Ok(results.pop().expect("translated root"))
    }
}

fn core(context: &mut Context, operator: Operator, arguments: &[Term]) -> Result<Term, String> {
    let result = match operator {
        Operator::Not => context.not(arguments[0]),
        Operator::And => context.and(arguments),
        Operator::Or => context.or(arguments),
        Operator::Distinct => context.distinct(arguments),
        Operator::Ite => context.ite(arguments[0], arguments[1], arguments[2]),
        Operator::Equal => {
            let equalities = arguments
                .windows(2)
                .map(|pair| context.equal(pair[0], pair[1]))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("{e:?}"))?;
            if equalities.len() == 1 {
                Ok(equalities[0])
            } else {
                context.and(&equalities)
            }
        }
        Operator::Xor => {
            let mut result = arguments[0];
            for &argument in &arguments[1..] {
                result = context
                    .xor(result, argument)
                    .map_err(|e| format!("{e:?}"))?;
            }
            Ok(result)
        }
        Operator::Implies => {
            let mut result = *arguments.last().expect("implication operands");
            for &argument in arguments[..arguments.len() - 1].iter().rev() {
                result = context
                    .implies(argument, result)
                    .map_err(|e| format!("{e:?}"))?;
            }
            Ok(result)
        }
    };
    result.map_err(|e| format!("{e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bridge_shares_definitions_let_and_typed_ite() {
        let input = source("(declare-datatype Nat ((zero) (succ (pred Nat)))) (define-fun step ((n Nat)) Nat (succ n)) (declare-const p Bool) (assert (= (let ((a zero)) (step a)) (succ zero))) (assert (= (ite p zero (succ zero)) zero))").unwrap();
        let equality = input.context.term(input.assertions[0]).unwrap();
        let children: Vec<_> = equality.arguments().collect();
        assert_eq!(children[0], children[1]);
        let children: Vec<_> = input
            .context
            .term(input.assertions[1])
            .unwrap()
            .arguments()
            .collect();
        assert_eq!(
            input.context.term_sort(children[0]).unwrap(),
            input.signature.sorts[0].sort
        );
        assert_eq!(
            input.context.term(children[0]).unwrap().operator,
            crate::term::Operator::Ite
        );
        assert!(!input.signature.sorts[0].finite);
        assert!(input.signature.sorts[0].constructors[0].finite);
    }

    #[test]
    fn bridge_lowers_match_binders_to_owned_selectors() {
        let input = source("(declare-datatype Nat ((zero) (succ (pred Nat)))) (declare-const x Nat) (assert (= (match x ((zero zero) ((succ n) n))) (pred x)))").unwrap();
        let children: Vec<_> = input
            .context
            .term(input.assertions[0])
            .unwrap()
            .arguments()
            .collect();
        let branches: Vec<_> = input
            .context
            .term(children[0])
            .unwrap()
            .arguments()
            .collect();
        assert_eq!(branches[2], children[1]);
    }

    #[test]
    fn bridge_instantiates_parameterized_sorts_and_finite_fields() {
        let input = source("(declare-datatype Box (par (T) ((box (value T))))) (declare-const x (Box Bool)) (assert (= (value x) true))").unwrap();
        assert_eq!(input.signature.sorts.len(), 1);
        assert!(input.signature.sorts[0].finite);
        assert_eq!(
            input.signature.sorts[0].constructors[0].fields,
            vec![input.context.bool_sort()]
        );
    }

    #[test]
    fn bridge_preserves_reader_status_and_separate_sort_function_namespaces() {
        let input = source("(set-logic QF_DT) (set-info :status sat) (declare-datatype E ((E))) (declare-const x E) (assert (= x E))").unwrap();
        assert_eq!(input.status, "sat");
        assert_eq!(input.signature.sorts.len(), 1);
        assert_eq!(input.assertions.len(), 1);
        assert!(source("(declare-datatype E ((a))) (declare-const a E)").is_err());
    }

    #[test]
    fn bridge_keeps_unused_monomorphic_declarations() {
        let input = source("(declare-datatype E ((a) (b)))").unwrap();
        assert_eq!(input.signature.sorts.len(), 1);
        assert_eq!(input.signature.sorts[0].constructors.len(), 2);
        assert!(input.signature.sorts[0].finite);
        assert!(input.assertions.is_empty());
    }

    #[test]
    fn bridge_classifies_infinite_ordinary_fields_and_recursive_dependencies() {
        let input = source("(declare-sort U 0) (declare-datatype R ((unit) (item (value U)))) (declare-datatypes ((A 0) (B 0)) (((az) (ab (toB B))) ((bz) (ba (toA A)))))").unwrap();
        assert_eq!(input.signature.sorts.len(), 3);
        assert!(input
            .signature
            .sorts
            .iter()
            .all(|instance| !instance.finite));
        assert!(input.signature.sorts[0].constructors[0].finite);
        assert!(!input.signature.sorts[0].constructors[1].finite);
    }

    #[test]
    fn bridge_translates_deep_constructor_terms_iteratively() {
        let depth = 2048;
        let term = format!("{}zero{}", "(succ ".repeat(depth), ")".repeat(depth));
        let text =
            format!("(declare-datatype Nat ((zero) (succ (pred Nat)))) (assert (= {term} zero))");
        let input = source(&text).unwrap();
        assert_eq!(input.context.storage_stats().live_terms, depth + 2);
    }
}
