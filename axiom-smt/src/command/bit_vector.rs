use super::*;
use crate::elaboration::bv_syntax::public::{intern_sort, parse_sort};

#[cold]
pub(super) fn dispatch_declaration(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Option<Result<CommandOutcomeKind, CommandError>> {
    match command {
        "declare-const" | "declare-fun" | "declare-sort" => {
            Some(declaration(session, root, forms, command))
        }
        "define-sort" => Some(define_sort(session, root, forms)),
        _ => None,
    }
}

pub(super) fn declaration(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    if command == "declare-sort" && session.config().logic.has_functions() {
        return super::execute_declare_sort(session, root, forms, command);
    }
    if command == "declare-sort" {
        return Err(error(
            root,
            root.span(),
            Some(command),
            CommandErrorKind::InvalidSort,
        ));
    }
    arity(
        root,
        command,
        forms.len(),
        if command == "declare-const" { 3 } else { 4 },
    )?;
    let name = symbol(root, forms.get(1), command)?;
    if crate::definition::is_core_name(name.text())
        || crate::term::BitVectorOperator::parse(name.text()).is_some()
        || session.function_symbol(name.text()).is_some()
        || session.has_assertion_named(name.text())
    {
        return Err(error(
            root,
            name.span(),
            Some(command),
            CommandErrorKind::DuplicateName(name.text().to_owned()),
        ));
    }
    let mut argument_sorts = Vec::new();
    let result = if command == "declare-const" {
        forms.get(2)
    } else {
        let arguments = items(root, forms.get(2), Some(command))?;
        if !arguments.is_empty() && !session.config().logic.has_functions() {
            return Err(error(
                root,
                forms.get(2).span(),
                Some(command),
                CommandErrorKind::InvalidSort,
            ));
        }
        for argument in arguments.iter() {
            let prepared = parse_sort(session, argument)
                .map_err(|failure| map_elaborate(root, command, failure))?;
            argument_sorts.push(
                intern_sort(session, prepared)
                    .map_err(|failure| map_session(root, command, argument.span(), failure))?,
            );
        }
        forms.get(3)
    };
    let prepared =
        parse_sort(session, result).map_err(|failure| map_elaborate(root, command, failure))?;
    let result = intern_sort(session, prepared)
        .map_err(|failure| map_session(root, command, result.span(), failure))?;
    let declaration = session
        .declare_name(name.text(), &argument_sorts, result)
        .map_err(|failure| map_session(root, command, name.span(), failure))?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::Declare(
        declaration,
    )))
}

pub(super) fn define_sort(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
) -> Result<CommandOutcomeKind, CommandError> {
    let command = "define-sort";
    arity(root, command, forms.len(), 4)?;
    let name = symbol(root, forms.get(1), command)?;
    if session.lookup_sort(name.text()).is_ok() {
        return Err(map_session(
            root,
            command,
            name.span(),
            SessionError::DuplicateSort(name.text().to_owned()),
        ));
    }
    let parameters = items(root, forms.get(2), Some(command))?;
    if !parameters.is_empty() {
        return Err(error(
            root,
            forms.get(2).span(),
            Some(command),
            CommandErrorKind::UnsupportedSortArity(parameters.len()),
        ));
    }
    let sort = parse_sort(session, forms.get(3))
        .map_err(|failure| map_elaborate(root, command, failure))?;
    let sort = intern_sort(session, sort)
        .map_err(|failure| map_session(root, command, name.span(), failure))?;
    let sort = session
        .define_sort(name.text(), sort)
        .map_err(|failure| map_session(root, command, name.span(), failure))?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::DefineSort(
        sort,
    )))
}
