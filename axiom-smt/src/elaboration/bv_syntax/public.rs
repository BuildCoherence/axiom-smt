use super::preparation::POLL_INTERVAL;
use super::{Environment, Failure, Kind, Operator as BvOperator, Prepared, Sort as BvSort};
use crate::definition::{DefinitionId, TemplateOperator};
use crate::elaboration::{
    ElaborateError, ElaborateErrorKind, ElaboratedTerm, ElaborationSeal, LoweringStep,
    ResolvedDeclaration,
};
use crate::reader::{Node, SExpr};
use crate::session::{Session, SessionError, UnknownReason};
use crate::term::{Declaration, Operator, Term};
use std::collections::HashMap;
use std::sync::Arc;

const MAX_DEFINITION_INSTANCE_NODES: usize = 8 << 20;

pub(crate) fn failure(root: Node<'_>, reason: impl std::fmt::Debug) -> ElaborateError {
    ElaborateError {
        span: root.span(),
        kind: ElaborateErrorKind::BitVector(format!("{reason:?}")),
    }
}

/// Keeps a resource stop typed, so that a command can answer unknown for it; invalid input keeps its message.
pub(crate) fn prepared_failure(root: Node<'_>, failure: Failure) -> ElaborateError {
    let reason = match failure {
        Failure::Invalid(error) => {
            return ElaborateError {
                span: error.span,
                kind: ElaborateErrorKind::BitVector(format!("{:?}", error.kind)),
            }
        }
        Failure::Stopped(reason) => UnknownReason::Stopped(reason),
        Failure::Incomplete { .. } => UnknownReason::IncompleteReasoning,
    };
    ElaborateError {
        span: root.span(),
        kind: ElaborateErrorKind::ResourceLimit(reason),
    }
}

#[derive(Clone, Default)]
pub(crate) struct PublicEnvironment {
    pub(crate) syntax: Environment,
    pub(crate) definitions: Vec<DefinitionId>,
    definition_indices: HashMap<DefinitionId, usize>,
    local_declarations: usize,
    local_definitions: usize,
}

pub(crate) struct EnvironmentDelta {
    declarations: Vec<(String, Vec<BvSort>, BvSort)>,
    definitions: Vec<(DefinitionId, String, super::Definition)>,
    arrays: Vec<(crate::term::Sort, (BvSort, BvSort))>,
}

/// Records `sort` and, for an array sort, its index and element sorts with any array sorts they contain.
fn array_rows(
    session: &Session,
    sort: BvSort,
    rows: &mut Vec<(crate::term::Sort, (BvSort, BvSort))>,
) -> Result<(), SessionError> {
    let mut pending = vec![sort];
    while let Some(BvSort::Array(array)) = pending.pop() {
        if rows.iter().any(|(known, _)| *known == array) {
            continue;
        }
        let roles = session
            .array_roles()
            .find(|roles| roles.array == array)
            .ok_or(SessionError::Term(crate::term::TermError::InvalidBitVector))?;
        let index = session.prepared_bit_vector_sort(roles.index)?;
        let element = session.prepared_bit_vector_sort(roles.element)?;
        rows.push((array, (index, element)));
        pending.extend([index, element]);
    }
    Ok(())
}

impl PublicEnvironment {
    pub(crate) fn child(&self) -> Self {
        Self {
            local_declarations: 0,
            local_definitions: 0,
            ..self.clone()
        }
    }

    pub(crate) fn is_current(&self, declarations: usize, definitions: usize) -> bool {
        self.local_declarations == declarations && self.local_definitions == definitions
    }

    pub(crate) fn prepare_extension(
        &self,
        session: &Session,
        declarations: &[Declaration],
        definitions: &[(String, DefinitionId)],
    ) -> Result<EnvironmentDelta, SessionError> {
        let declarations = declarations[self.local_declarations..]
            .iter()
            .map(|&declaration| {
                let view = session.declaration(declaration)?;
                let arguments = view
                    .arguments
                    .iter()
                    .map(|&sort| session.prepared_bit_vector_sort(sort))
                    .collect::<Result<Vec<_>, SessionError>>()?;
                Ok((
                    view.name.to_owned(),
                    arguments,
                    session.prepared_bit_vector_sort(view.result)?,
                ))
            })
            .collect::<Result<Vec<_>, SessionError>>()?;
        // Functions of this delta are inserted after the environment's own, in declaration order.
        let mut functions = HashMap::new();
        for (name, arguments, _) in &declarations {
            if !arguments.is_empty() {
                functions.insert(name.clone(), self.syntax.functions.len() + functions.len());
            }
        }
        let mut prepared = Vec::new();
        let mut indices = HashMap::new();
        for (name, id) in &definitions[self.local_definitions..] {
            let definition = session.definition(*id)?;
            let body = prepare_native_definition(
                session,
                &definition,
                &|id| {
                    self.definition_indices
                        .get(&id)
                        .or_else(|| indices.get(&id))
                        .copied()
                },
                &|name| {
                    functions
                        .get(name)
                        .copied()
                        .or_else(|| self.syntax.function_index(name))
                },
            )?;
            indices.insert(*id, self.definitions.len() + prepared.len());
            prepared.push((*id, name.clone(), body));
        }
        let mut arrays = Vec::new();
        for (_, arguments, result) in &declarations {
            for &sort in arguments.iter().chain([result]) {
                array_rows(session, sort, &mut arrays)?;
            }
        }
        for (_, _, definition) in &prepared {
            for &sort in definition
                .parameters
                .iter()
                .map(|(_, sort)| sort)
                .chain(definition.body.nodes.iter().map(|node| &node.sort))
            {
                array_rows(session, sort, &mut arrays)?;
            }
        }
        Ok(EnvironmentDelta {
            declarations,
            definitions: prepared,
            arrays,
        })
    }

    pub(crate) fn extend(&mut self, delta: EnvironmentDelta) {
        self.syntax.arrays.extend(delta.arrays);
        self.local_declarations += delta.declarations.len();
        for (name, arguments, sort) in delta.declarations {
            if arguments.is_empty() {
                self.syntax.insert_constant(&name, sort);
            } else {
                self.syntax.insert_function(&name, arguments, sort);
            }
        }
        self.local_definitions += delta.definitions.len();
        for (id, name, definition) in delta.definitions {
            self.definition_indices.insert(id, self.definitions.len());
            self.definitions.push(id);
            self.syntax.insert_definition(&name, definition);
        }
    }
}

pub(crate) fn environment(session: &Session) -> Result<Arc<PublicEnvironment>, SessionError> {
    session.bit_vector_environment()
}

fn prepare_native_definition(
    session: &Session,
    definition: &crate::definition::Definition,
    index: &impl Fn(DefinitionId) -> Option<usize>,
    function: &impl Fn(&str) -> Option<usize>,
) -> Result<super::Definition, SessionError> {
    let mut nodes: Vec<super::PreparedNode> = Vec::new();
    for node in &definition.template.nodes {
        let kind = match node.operator {
            TemplateOperator::Parameter(index) => Kind::Parameter(index),
            TemplateOperator::Quantified(_) | TemplateOperator::Shift(_) => {
                return Err(SessionError::QuantifierOutsideLogic(session.config().logic))
            }
            TemplateOperator::Binding(_) | TemplateOperator::Alias => {
                nodes[node.arguments[0]].kind.clone()
            }
            TemplateOperator::Declaration(declaration)
                if session.array_role(declaration).is_some() =>
            {
                Kind::Array {
                    store: session.array_role(declaration) == Some(true),
                    arguments: node.arguments.clone().into_boxed_slice(),
                }
            }
            TemplateOperator::Declaration(declaration) => {
                let name = session.declaration(declaration)?.name;
                if node.arguments.is_empty() {
                    Kind::Symbol(name.to_owned())
                } else {
                    Kind::Function {
                        function: function(name)
                            .ok_or_else(|| SessionError::UnknownDeclaration(name.to_owned()))?,
                        arguments: node.arguments.clone().into_boxed_slice(),
                    }
                }
            }
            TemplateOperator::Definition(id) => Kind::Call {
                definition: index(id).ok_or(SessionError::UnknownDefinition)?,
                arguments: node.arguments.clone().into_boxed_slice(),
            },
            TemplateOperator::Core(Operator::BoolConst(value)) => Kind::Boolean(value),
            TemplateOperator::Core(Operator::BitVector(operation)) => {
                let descriptor = session.bit_vector_descriptor(operation)?;
                if let Some(operator) = descriptor.operator {
                    Kind::Apply {
                        operator,
                        arguments: node.arguments.clone().into_boxed_slice(),
                    }
                } else {
                    Kind::Literal(
                        num_bigint::BigUint::parse_bytes(
                            descriptor
                                .literal
                                .as_deref()
                                .expect("literal descriptor")
                                .as_bytes(),
                            10,
                        )
                        .expect("exact stored literal"),
                    )
                }
            }
            TemplateOperator::Core(operator) => Kind::Apply {
                operator: core_operator(operator),
                arguments: node.arguments.clone().into_boxed_slice(),
            },
        };
        nodes.push(super::PreparedNode {
            kind,
            sort: session.prepared_bit_vector_sort(node.sort)?,
            span: node.source.clone(),
        });
    }
    Ok(super::Definition {
        parameters: definition
            .parameters
            .iter()
            .map(|parameter| {
                Ok((
                    parameter.name.clone(),
                    session.prepared_bit_vector_sort(parameter.sort)?,
                ))
            })
            .collect::<Result<_, SessionError>>()?,
        body: Prepared {
            nodes,
            root: definition.template.root,
            binding_forms: definition.template.bindings.len(),
        },
    })
}

fn core_operator(operator: Operator) -> BvOperator {
    match operator {
        Operator::Not => BvOperator::Not,
        Operator::And => BvOperator::And,
        Operator::Or => BvOperator::Or,
        Operator::Xor => BvOperator::Xor,
        Operator::Implies => BvOperator::Implies,
        Operator::Equal => BvOperator::Equal,
        Operator::Distinct => BvOperator::Distinct,
        Operator::Ite => BvOperator::Ite,
        _ => unreachable!("BV definitions contain typed core operators"),
    }
}

pub(crate) fn ground_operator(operator: BvOperator) -> Option<Operator> {
    Some(match operator {
        BvOperator::Not => Operator::Not,
        BvOperator::And => Operator::And,
        BvOperator::Or => Operator::Or,
        BvOperator::Xor => Operator::Xor,
        BvOperator::Implies => Operator::Implies,
        BvOperator::Equal => Operator::Equal,
        BvOperator::Distinct => Operator::Distinct,
        BvOperator::Ite => Operator::Ite,
        _ => return None,
    })
}

struct Instance<'a, Results> {
    graph: &'a Prepared,
    parameters: Vec<Term>,
    resolved: Results,
}

trait ResolvedTerms: Default {
    fn with_nodes(nodes: usize) -> Self;
    fn value(&self, id: usize) -> Option<Term>;
    fn record(&mut self, id: usize, term: Term);
}

impl ResolvedTerms for Vec<Option<Term>> {
    // Prepared node IDs are dense, so lookups need no hashing.
    fn with_nodes(nodes: usize) -> Self {
        vec![None; nodes]
    }

    fn value(&self, id: usize) -> Option<Term> {
        self[id]
    }

    fn record(&mut self, id: usize, term: Term) {
        self[id] = Some(term);
    }
}

#[cfg(test)]
impl ResolvedTerms for HashMap<usize, Term> {
    fn with_nodes(_nodes: usize) -> Self {
        Self::new()
    }

    fn value(&self, id: usize) -> Option<Term> {
        self.get(&id).copied()
    }

    fn record(&mut self, id: usize, term: Term) {
        self.insert(id, term);
    }
}

enum Step {
    Visit(usize, usize),
    Finish(usize, usize),
    Return(usize, usize, usize),
}

pub(crate) fn elaborate(
    session: &mut Session,
    original: SExpr,
    root: Node<'_>,
    assertion: bool,
) -> Result<ElaboratedTerm, ElaborateError> {
    elaborate_with_limit(
        session,
        original,
        root,
        assertion,
        MAX_DEFINITION_INSTANCE_NODES,
    )
}

fn elaborate_with_limit(
    session: &mut Session,
    original: SExpr,
    root: Node<'_>,
    assertion: bool,
    expansion_limit: usize,
) -> Result<ElaboratedTerm, ElaborateError> {
    let Lowered {
        term,
        steps,
        declarations,
    } = lower_with_limit::<true>(session, root, assertion, expansion_limit)?;
    let seal = Arc::new(ElaborationSeal {
        owner: session.identity(),
        generation: session.query_generation(),
        original: original.clone(),
        term,
        steps: steps.clone(),
        declarations: declarations.clone(),
        bindings: Vec::new(),
        substitutions: Vec::new(),
        expansions: Vec::new(),
    });
    Ok(ElaboratedTerm {
        original,
        term,
        steps,
        declarations,
        bindings: Vec::new(),
        substitutions: Vec::new(),
        expansions: Vec::new(),
        seal,
    })
}

pub(crate) fn elaborate_term(
    session: &mut Session,
    root: Node<'_>,
    assertion: bool,
) -> Result<Term, ElaborateError> {
    lower_with_limit::<false>(session, root, assertion, MAX_DEFINITION_INSTANCE_NODES)
        .map(|lowered| lowered.term)
}

#[cfg_attr(test, derive(Debug, Eq, PartialEq))]
struct Lowered {
    term: Term,
    steps: Vec<LoweringStep>,
    declarations: Vec<ResolvedDeclaration>,
}

fn lower_with_limit<const RETAIN: bool>(
    session: &mut Session,
    root: Node<'_>,
    assertion: bool,
    expansion_limit: usize,
) -> Result<Lowered, ElaborateError> {
    lower_with_results::<RETAIN, Vec<Option<Term>>>(session, root, assertion, expansion_limit)
}

fn lower_with_results<const RETAIN: bool, Results: ResolvedTerms>(
    session: &mut Session,
    root: Node<'_>,
    assertion: bool,
    expansion_limit: usize,
) -> Result<Lowered, ElaborateError> {
    let environment = environment(session).map_err(|error| failure(root, error))?;
    let control = session.command_control();
    let graph = super::prepare(root, &environment.syntax, &control, usize::MAX)
        .map_err(|error| prepared_failure(root, error))?;
    if assertion && graph.nodes[graph.root].sort != BvSort::Bool {
        return Err(failure(root, "non-Boolean assertion"));
    }
    let mut instances = vec![Instance {
        graph: &graph,
        parameters: Vec::new(),
        resolved: Results::with_nodes(graph.nodes.len()),
    }];
    let mut pending = vec![Step::Visit(0, graph.root)];
    let mut steps = Vec::new();
    let mut declarations = Vec::new();
    // One instance per definition and argument terms: a shared call is not expanded again.
    let mut calls: HashMap<(usize, Vec<Term>), Term> = HashMap::new();
    let mut work = 0usize;
    let mut expanded_nodes = 0usize;
    let term = session.with_command_terms(|session| {
        while let Some(step) = pending.pop() {
            if work.is_multiple_of(POLL_INTERVAL) {
                control
                    .poll()
                    .map_err(|reason| prepared_failure(root, Failure::Stopped(reason)))?;
            }
            work = work.wrapping_add(1);
            match step {
                Step::Visit(instance, id) => {
                    if instances[instance].resolved.value(id).is_some() {
                        continue;
                    }
                    pending.push(Step::Finish(instance, id));
                    match &instances[instance].graph.nodes[id].kind {
                        Kind::Apply { arguments, .. }
                        | Kind::Call { arguments, .. }
                        | Kind::Function { arguments, .. }
                        | Kind::Array { arguments, .. } => {
                            pending.extend(
                                arguments.iter().rev().map(|&id| Step::Visit(instance, id)),
                            );
                        }
                        _ => {}
                    }
                }
                Step::Finish(instance, id) => {
                    let node = &instances[instance].graph.nodes[id];
                    let result = match &node.kind {
                        Kind::Boolean(value) => session.bool_const(*value),
                        Kind::Literal(value) => {
                            let BvSort::BitVector(width) = node.sort else {
                                unreachable!()
                            };
                            session.bit_vector_literal(&value.to_string(), width.get())
                        }
                        Kind::Symbol(name) => {
                            let declaration = session
                                .lookup_declaration(name)
                                .map_err(|error| failure(root, error))?;
                            if RETAIN {
                                declarations.push(ResolvedDeclaration {
                                    source: node.span.clone(),
                                    declaration,
                                });
                            }
                            session.apply(declaration, &[])
                        }
                        Kind::Parameter(index) => Ok(instances[instance].parameters[*index]),
                        Kind::Apply {
                            operator,
                            arguments,
                        } => {
                            let arguments: Vec<_> = arguments
                                .iter()
                                .map(|&id| {
                                    instances[instance]
                                        .resolved
                                        .value(id)
                                        .expect("completed argument")
                                })
                                .collect();
                            session.bit_vector_apply(*operator, &arguments)
                        }
                        Kind::Call {
                            definition,
                            arguments,
                        } => {
                            let parameters: Vec<_> = arguments
                                .iter()
                                .map(|&id| {
                                    instances[instance]
                                        .resolved
                                        .value(id)
                                        .expect("completed argument")
                                })
                                .collect();
                            let key = (*definition, parameters);
                            if let Some(&result) = calls.get(&key) {
                                instances[instance].resolved.record(id, result);
                                continue;
                            }
                            let (_, parameters) = key;
                            let body = &environment.syntax.definitions[*definition].body;
                            let expanded = expanded_nodes.checked_add(body.nodes.len());
                            if expanded.is_none_or(|nodes| nodes > expansion_limit) {
                                let reason = control
                                    .exhaust(crate::check_control::ResourceKind::Memory)
                                    .expect_err(
                                        "definition expansion exhaustion stops its command",
                                    );
                                return Err(prepared_failure(root, Failure::Stopped(reason)));
                            }
                            expanded_nodes = expanded.unwrap();
                            let next = instances.len();
                            instances.push(Instance {
                                graph: body,
                                parameters,
                                resolved: Results::with_nodes(body.nodes.len()),
                            });
                            pending.push(Step::Return(instance, id, next));
                            pending.push(Step::Visit(next, body.root));
                            continue;
                        }
                        // The lazy error keeps the measured release bytes.
                        #[allow(clippy::unnecessary_lazy_evaluations)]
                        Kind::Array { store, arguments } => {
                            let arguments: Vec<_> = arguments
                                .iter()
                                .map(|&id| {
                                    instances[instance]
                                        .resolved
                                        .value(id)
                                        .expect("completed argument")
                                })
                                .collect();
                            let BvSort::Array(array) =
                                instances[instance].graph.nodes[arguments_head(node)].sort
                            else {
                                unreachable!("an array operation's first argument is an array")
                            };
                            session
                                .array_operator(if *store { "store" } else { "select" }, array)
                                .ok_or_else(|| {
                                    SessionError::Term(crate::term::TermError::InvalidBitVector)
                                })
                                .and_then(|declaration| session.apply(declaration, &arguments))
                        }
                        Kind::Function {
                            function,
                            arguments,
                        } => {
                            let name = &environment.syntax.functions[*function].name;
                            let declaration = session
                                .lookup_declaration(name)
                                .map_err(|error| failure(root, error))?;
                            if RETAIN {
                                declarations.push(ResolvedDeclaration {
                                    source: node.span.clone(),
                                    declaration,
                                });
                            }
                            let arguments: Vec<_> = arguments
                                .iter()
                                .map(|&id| {
                                    instances[instance]
                                        .resolved
                                        .value(id)
                                        .expect("completed argument")
                                })
                                .collect();
                            session.apply(declaration, &arguments)
                        }
                    }
                    .map_err(|error| match error {
                        SessionError::Term(crate::term::TermError::IdentityExhausted(
                            crate::term::IdentityKind::Term,
                        )) => crate::elaboration::session_error(root, error),
                        _ => failure(root, error),
                    })?;
                    if RETAIN {
                        steps.push(LoweringStep {
                            source: node.span.clone(),
                            term: result,
                        });
                    }
                    instances[instance].resolved.record(id, result);
                }
                Step::Return(instance, id, child) => {
                    let child = &mut instances[child];
                    let result = child
                        .resolved
                        .value(child.graph.root)
                        .expect("completed definition");
                    let parameters = std::mem::take(&mut child.parameters);
                    child.resolved = Results::default();
                    let &Kind::Call { definition, .. } = &instances[instance].graph.nodes[id].kind
                    else {
                        unreachable!("a returning instance answers a call")
                    };
                    calls.insert((definition, parameters), result);
                    instances[instance].resolved.record(id, result);
                }
            }
        }
        Ok(instances[0]
            .resolved
            .value(graph.root)
            .expect("completed root"))
    })?;
    Ok(Lowered {
        term,
        steps,
        declarations,
    })
}

#[cfg(test)]
pub(crate) fn assert_memoization_equivalent(session: &mut Session, original: Node<'_>) {
    let root = if crate::elaboration::assertion_name(original)
        .unwrap()
        .is_some()
    {
        crate::elaboration::annotated_body(original)
    } else {
        original
    };
    let hashed = lower_with_results::<true, HashMap<usize, Term>>(
        session,
        root,
        true,
        MAX_DEFINITION_INSTANCE_NODES,
    );
    let indexed = lower_with_limit::<true>(session, root, true, MAX_DEFINITION_INSTANCE_NODES);
    assert_eq!(indexed, hashed);
    let hashed = lower_with_results::<false, HashMap<usize, Term>>(
        session,
        root,
        true,
        MAX_DEFINITION_INSTANCE_NODES,
    );
    let indexed = lower_with_limit::<false>(session, root, true, MAX_DEFINITION_INSTANCE_NODES);
    assert_eq!(indexed, hashed);
}

fn arguments_head(node: &super::PreparedNode) -> usize {
    let Kind::Array { arguments, .. } = &node.kind else {
        unreachable!("an array operation")
    };
    arguments[0]
}

/// Parses a Boolean, bit-vector or (under an array logic) array sort; an array sort is interned
/// with its select and store roles.
pub(crate) fn parse_sort(session: &mut Session, root: Node<'_>) -> Result<BvSort, ElaborateError> {
    if let crate::reader::NodeKind::List(items) = root.kind() {
        if items.len() == 3
            && session.config().logic.has_arrays()
            && super::identifier(items.get(0)) == Some("Array")
        {
            let index = parse_sort(session, items.get(1))?;
            let element = parse_sort(session, items.get(2))?;
            let index = intern_sort(session, index).map_err(|error| failure(root, error))?;
            let element = intern_sort(session, element).map_err(|error| failure(root, error))?;
            let array = session
                .intern_array_sort(index, element)
                .map_err(|error| failure(root, error))?;
            return session
                .prepared_bit_vector_sort(array)
                .map_err(|error| failure(root, error));
        }
    }
    if let crate::reader::NodeKind::Atom(token) = root.kind() {
        if matches!(
            token.kind(),
            crate::reader::TokenKind::SimpleSymbol | crate::reader::TokenKind::QuotedSymbol
        ) {
            if let Ok(sort) = session.lookup_sort(token.text()) {
                return session
                    .prepared_bit_vector_sort(sort)
                    .map_err(|error| failure(root, error));
            }
        }
    }
    super::sort(root).map_err(|error| failure(root, error))
}

pub(crate) fn intern_sort(
    session: &mut Session,
    sort: BvSort,
) -> Result<crate::term::Sort, SessionError> {
    match sort {
        BvSort::Bool => Ok(session.bool_sort()),
        BvSort::BitVector(width) => session.bit_vector_sort(width.get()),
        BvSort::Array(sort) | BvSort::Uninterpreted(sort) => Ok(sort),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_control::{ResourceKind, StopReason};
    use crate::query::CheckLimits;
    use crate::reader::{FormReader, ReadOutcome};

    fn session() -> Session {
        let mut session = Session::try_with_config(crate::query::SessionConfig {
            logic: crate::query::Logic::QfBv,
            ..Default::default()
        })
        .unwrap();
        let mut reader = FormReader::new("definition.smt2");
        reader
            .feed(b"(define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvnot x))")
            .unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            crate::command::execute(&mut session, form.to_sexpr(), CheckLimits::default()).unwrap();
        }
        session
    }

    fn expression(
        session: &mut Session,
        text: &str,
        limit: usize,
    ) -> Result<ElaboratedTerm, ElaborateError> {
        let mut reader = FormReader::new("expression.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expression");
        };
        elaborate_with_limit(session, form.to_sexpr(), form, true, limit)
    }

    #[test]
    fn distinct_definition_expansions_return_memory_stop() {
        let mut session = session();
        let limit = environment(&session).unwrap().syntax.definitions[0]
            .body
            .nodes
            .len();
        let result = expression(&mut session, "(= (f #x00) (f #x01))", limit);
        let expected = UnknownReason::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory));
        assert!(
            matches!(result, Err(ElaborateError { kind: ElaborateErrorKind::ResourceLimit(reason), .. }) if reason == expected)
        );
        assert_eq!(session.assertions().count(), 0);
        assert!(expression(&mut session, "(= (f #x00) (f #x01))", usize::MAX).is_ok());
    }

    #[test]
    fn shared_definition_calls_and_root_graph_keep_their_budget() {
        let mut session = session();
        let limit = environment(&session).unwrap().syntax.definitions[0]
            .body
            .nodes
            .len();
        assert!(expression(&mut session, "(= (f #x00) (f #x00))", limit).is_ok());
        assert!(expression(&mut session, "(= #x00 #x00)", 0).is_ok());
    }

    #[test]
    fn omitted_records_preserve_terms_for_symbols_functions_arrays_and_calls() {
        for (logic, declaration, expressions) in [
            (
                crate::query::Logic::QfBv,
                "(define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvnot x))",
                [
                    "(= (f #x00) (f #x00))",
                    "(let ((x #x07)) (= ((_ extract 3 0) x) #x7))",
                ],
            ),
            (
                crate::query::Logic::QfUfBv,
                "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))",
                ["(= (f #x00) #x01)", "(= (f #x00) (f #x00))"],
            ),
            (
                crate::query::Logic::QfAbv,
                "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))",
                [
                    "(= (select a #x00) #x01)",
                    "(= (select (store a #x00 #x01) #x00) #x01)",
                ],
            ),
        ] {
            let mut session = Session::try_with_config(crate::query::SessionConfig {
                logic,
                ..Default::default()
            })
            .unwrap();
            let mut reader = FormReader::new("declaration.smt2");
            reader.feed(declaration.as_bytes()).unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("declaration");
            };
            crate::command::execute(&mut session, form.to_sexpr(), CheckLimits::default()).unwrap();
            for text in expressions {
                let mut reader = FormReader::new("expression.smt2");
                reader.feed(text.as_bytes()).unwrap();
                reader.finish();
                let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                    panic!("expression");
                };
                let retained =
                    lower_with_limit::<true>(&mut session, form, true, usize::MAX).unwrap();
                let before = session.stats();
                let omitted =
                    lower_with_limit::<false>(&mut session, form, true, usize::MAX).unwrap();
                assert_eq!(omitted.term, retained.term);
                assert_eq!(session.stats(), before);
                assert!(!retained.steps.is_empty());
                assert_eq!(
                    retained.declarations.is_empty(),
                    logic == crate::query::Logic::QfBv
                );
                assert!(omitted.steps.is_empty());
                assert!(omitted.declarations.is_empty());
                assert_eq!(
                    elaborate_term(&mut session, form, true).unwrap(),
                    retained.term
                );
            }
        }
    }

    #[test]
    fn omitted_assertion_preserves_a_satisfiable_answer() {
        let mut session = session();
        let mut reader = FormReader::new("assertion.smt2");
        reader.feed(b"(assert (= (f #x00) #xff))").unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("assertion");
        };
        let config = session.config();
        crate::command::execute_node(
            &mut session,
            form,
            CheckLimits::default(),
            config,
            crate::command::SourceRecords::Omitted,
        )
        .unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            crate::session::CheckStatus::Sat
        );
    }

    #[test]
    fn omitted_records_preserve_sort_errors_and_expansion_limits() {
        for (text, assertion, limit) in [
            ("(= (f #x00) (f #x01))", true, 0),
            ("(f #x00)", true, usize::MAX),
            ("(bvadd #x00 #b0)", false, usize::MAX),
            ("missing", false, usize::MAX),
        ] {
            let mut session = session();
            let mut reader = FormReader::new("expression.smt2");
            reader.feed(text.as_bytes()).unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("expression");
            };
            let retained = lower_with_limit::<true>(&mut session, form, assertion, limit)
                .map(|lowered| lowered.term);
            let omitted = lower_with_limit::<false>(&mut session, form, assertion, limit)
                .map(|lowered| lowered.term);
            assert!(retained.is_err());
            assert_eq!(omitted, retained);
        }
    }

    #[test]
    fn sparse_bodies_and_shared_nested_calls_preserve_answers() {
        for records in [
            crate::command::SourceRecords::Retained,
            crate::command::SourceRecords::Omitted,
        ] {
            let mut session = session();
            let mut reader = FormReader::new("definition.smt2");
            reader
                .feed(
                    b"(define-fun g ((x (_ BitVec 8)) (unused (_ BitVec 8))) (_ BitVec 8)
                        (let ((dead (bvadd unused #x02))) (f x)))
                      (define-fun h ((x (_ BitVec 8))) (_ BitVec 8)
                        (g (g x #x02) #x03))
                      (assert (not (and (= (g #x00 #x01) #xff)
                                        (= (h #x00) (h #x00) #x00))))",
                )
                .unwrap();
            reader.finish();
            while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                if let crate::reader::NodeKind::List(items) = form.kind() {
                    if matches!(items.first().map(Node::kind),
                        Some(crate::reader::NodeKind::Atom(token)) if token.text() == "assert")
                    {
                        assert_memoization_equivalent(&mut session, items.get(1));
                    }
                }
                let config = session.config();
                crate::command::execute_node(
                    &mut session,
                    form,
                    CheckLimits::default(),
                    config,
                    records,
                )
                .unwrap();
            }
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                crate::session::CheckStatus::Unsat
            );
        }
    }

    fn profile_assertion_elaboration(retain: bool) {
        let count = std::env::var("AXIOM_SETUP_N")
            .unwrap_or_else(|_| "16384".to_owned())
            .parse::<usize>()
            .unwrap();
        let mut text = String::from("(and");
        for _ in 0..count {
            text.push_str(" (= (bvadd #x01 #x02) #x03)");
        }
        text.push(')');
        let mut reader = FormReader::new("expression.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expression");
        };
        let mut session = session();
        for _ in 0..8 {
            let term = if retain {
                elaborate_with_limit(&mut session, form.to_sexpr(), form, true, usize::MAX)
                    .unwrap()
                    .term
            } else {
                elaborate_term(&mut session, form, true).unwrap()
            };
            std::hint::black_box(term);
        }
    }

    #[test]
    #[ignore]
    fn recorded_assertion_elaboration_profile() {
        profile_assertion_elaboration(true);
    }

    #[test]
    #[ignore]
    fn omitted_assertion_elaboration_profile() {
        profile_assertion_elaboration(false);
    }
}
