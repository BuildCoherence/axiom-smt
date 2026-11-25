use super::*;
use crate::check_control::CheckControl;
use crate::elaboration::bv_syntax::public::{
    environment, ground_operator, intern_sort, parse_sort,
};
use crate::elaboration::bv_syntax::{self as bv, Kind, Operator as BvOperator};
use crate::query::CheckLimits;
use crate::reader::{Node, NodeKind, Syntax};

pub(super) fn define(
    session: &mut Session,
    original: SExpr,
) -> Result<DefinitionId, DefinitionError> {
    let syntax = Syntax::from_tree(&original);
    define_with_source(session, syntax.root(), || original)
}

pub(super) fn define_node(
    session: &mut Session,
    root: Node<'_>,
) -> Result<DefinitionId, DefinitionError> {
    define_with_source(session, root, || root.to_sexpr())
}

fn define_with_source(
    session: &mut Session,
    root: Node<'_>,
    original: impl FnOnce() -> SExpr,
) -> Result<DefinitionId, DefinitionError> {
    let prepared = prepare(session, root, original)?;
    session
        .register_definition(prepared)
        .map_err(|failure| error(&root.span(), DefinitionErrorKind::Session(failure)))
}

fn prepare(
    session: &mut Session,
    root: Node<'_>,
    original: impl FnOnce() -> SExpr,
) -> Result<PreparedDefinition, DefinitionError> {
    let invalid = |span: SourceSpan, reason: String| DefinitionError {
        span,
        kind: DefinitionErrorKind::UnsupportedTerm(reason),
    };
    let NodeKind::List(items) = root.kind() else {
        return Err(error(&root.span(), DefinitionErrorKind::MalformedCommand));
    };
    if items.len() != 5 {
        return Err(error(&root.span(), DefinitionErrorKind::MalformedCommand));
    }
    if !matches!(items.get(0).kind(), NodeKind::Atom(token)
        if token.kind() == TokenKind::Reserved && token.text() == "define-fun")
    {
        return Err(error(
            &items.get(0).span(),
            DefinitionErrorKind::MalformedCommand,
        ));
    }
    let name = bv::binder(items.get(1))
        .map_err(|failure| invalid(failure.span, format!("{:?}", failure.kind)))?;
    if name.starts_with('.') || is_core_name(name) || session.function_symbol(name).is_some() {
        return Err(error(
            &items.get(1).span(),
            DefinitionErrorKind::Session(SessionError::DuplicateDeclaration(name.to_owned())),
        ));
    }
    let NodeKind::List(parameters) = items.get(2).kind() else {
        return Err(error(
            &items.get(2).span(),
            DefinitionErrorKind::MalformedParameter,
        ));
    };
    let mut names = HashSet::new();
    let mut prepared_parameters = Vec::new();
    let mut sources = Vec::new();
    for parameter in parameters.iter() {
        let NodeKind::List(pair) = parameter.kind() else {
            return Err(error(
                &parameter.span(),
                DefinitionErrorKind::MalformedParameter,
            ));
        };
        if pair.len() != 2 {
            return Err(error(
                &parameter.span(),
                DefinitionErrorKind::MalformedParameter,
            ));
        }
        let name = bv::binder(pair.get(0))
            .map_err(|failure| invalid(failure.span, format!("{:?}", failure.kind)))?;
        if !names.insert(name) {
            return Err(error(
                &pair.get(0).span(),
                DefinitionErrorKind::DuplicateParameter(name.to_owned()),
            ));
        }
        let sort = parse_sort(session, pair.get(1))
            .map_err(|failure| invalid(failure.span, format!("{:?}", failure.kind)))?;
        prepared_parameters.push((name.to_owned(), sort));
        sources.push(pair.get(0).span());
    }
    let result = parse_sort(session, items.get(3))
        .map_err(|failure| invalid(failure.span, format!("{:?}", failure.kind)))?;
    let environment = environment(session)
        .map_err(|failure| error(&root.span(), DefinitionErrorKind::Session(failure)))?;
    let prepared = bv::prepare_definition(
        items.get(4),
        &environment.syntax,
        prepared_parameters,
        result,
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    )
    .map_err(|failure| invalid(items.get(4).span(), format!("{failure:?}")))?;
    let mut native_parameters = Vec::new();
    for ((name, sort), source) in prepared.parameters.iter().zip(sources) {
        native_parameters.push(DefinitionParameter {
            name: name.clone(),
            source,
            sort: intern_sort(session, *sort)
                .map_err(|failure| error(&root.span(), DefinitionErrorKind::Session(failure)))?,
        });
    }
    let mut nodes: Vec<TemplateNode> = Vec::new();
    let mut mapped = Vec::new();
    for mut node in prepared.body.nodes {
        let sort = intern_sort(session, node.sort)
            .map_err(|failure| error(&node.span, DefinitionErrorKind::Session(failure)))?;
        #[cfg(test)]
        let expected_arguments = tests::mapped_arguments(&node.kind, &mapped);
        let mut arguments = match &mut node.kind {
            Kind::Call { arguments, .. }
            | Kind::Apply { arguments, .. }
            | Kind::Array { arguments, .. }
            | Kind::Function { arguments, .. } => std::mem::take(arguments).into_vec(),
            _ => Vec::new(),
        };
        for argument in &mut arguments {
            *argument = mapped[*argument];
        }
        #[cfg(test)]
        assert_eq!(arguments, expected_arguments);
        let operator = match &node.kind {
            Kind::Parameter(index) => TemplateOperator::Parameter(*index),
            Kind::Boolean(value) => TemplateOperator::Core(Operator::BoolConst(*value)),
            Kind::Literal(value) => {
                let bv::Sort::BitVector(width) = node.sort else {
                    unreachable!()
                };
                let term = session
                    .bit_vector_literal(&value.to_string(), width.get())
                    .map_err(|failure| error(&node.span, DefinitionErrorKind::Session(failure)))?;
                TemplateOperator::Core(
                    session
                        .term(term)
                        .map_err(|failure| {
                            error(&node.span, DefinitionErrorKind::Session(failure))
                        })?
                        .operator,
                )
            }
            Kind::Symbol(name) => TemplateOperator::Declaration(
                session
                    .lookup_declaration(name)
                    .map_err(|failure| error(&node.span, DefinitionErrorKind::Session(failure)))?,
            ),
            Kind::Call { definition, .. } => {
                TemplateOperator::Definition(environment.definitions[*definition])
            }
            Kind::Apply { operator, .. } => {
                if *operator == BvOperator::Equal && arguments.len() > 2 {
                    let mut pairs = Vec::new();
                    for pair in arguments.windows(2) {
                        pairs.push(nodes.len());
                        nodes.push(TemplateNode {
                            source: node.span.clone(),
                            sort,
                            operator: TemplateOperator::Core(Operator::Equal),
                            arguments: pair.to_vec(),
                        });
                    }
                    arguments = pairs;
                    TemplateOperator::Core(Operator::And)
                } else if *operator == BvOperator::Implies && arguments.len() > 2 {
                    let mut last = arguments.pop().expect("implication result");
                    while arguments.len() > 1 {
                        let left = arguments.pop().expect("implication premise");
                        let id = nodes.len();
                        nodes.push(TemplateNode {
                            source: node.span.clone(),
                            sort,
                            operator: TemplateOperator::Core(Operator::Implies),
                            arguments: vec![left, last],
                        });
                        last = id;
                    }
                    arguments.push(last);
                    TemplateOperator::Core(Operator::Implies)
                } else if let Some(operator) = ground_operator(*operator) {
                    TemplateOperator::Core(operator)
                } else {
                    let sorts = arguments
                        .iter()
                        .map(|&id| nodes[id].sort)
                        .collect::<Vec<_>>();
                    TemplateOperator::Core(
                        session
                            .bit_vector_template_operator(*operator, &sorts)
                            .map_err(|failure| {
                                error(&node.span, DefinitionErrorKind::Session(failure))
                            })?,
                    )
                }
            }
            Kind::Array { store, .. } => {
                let array = nodes[arguments[0]].sort;
                TemplateOperator::Declaration(
                    session
                        .array_operator(if *store { "store" } else { "select" }, array)
                        .ok_or_else(|| {
                            error(
                                &node.span,
                                DefinitionErrorKind::Session(SessionError::Term(
                                    crate::term::TermError::InvalidBitVector,
                                )),
                            )
                        })?,
                )
            }
            Kind::Function { function, .. } => TemplateOperator::Declaration(
                session
                    .lookup_declaration(&environment.syntax.functions[*function].name)
                    .map_err(|failure| error(&node.span, DefinitionErrorKind::Session(failure)))?,
            ),
        };
        mapped.push(nodes.len());
        nodes.push(TemplateNode {
            source: node.span.clone(),
            sort,
            operator,
            arguments,
        });
    }
    Ok(PreparedDefinition {
        owner: session.identity(),
        generation: session.query_generation(),
        name: name.to_owned(),
        name_source: items.get(1).span(),
        original: original(),
        parameters: native_parameters,
        result: intern_sort(session, result)
            .map_err(|failure| error(&root.span(), DefinitionErrorKind::Session(failure)))?,
        template: DefinitionTemplate {
            nodes,
            bindings: Vec::new(),
            root: mapped[prepared.body.root],
        },
    })
}

#[cfg(test)]
mod tests;
