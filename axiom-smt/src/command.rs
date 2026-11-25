use crate::definition::{define_fun_node, DefinitionError, DefinitionId};
use crate::elaboration::{
    elaborate_assertion_node, elaborate_assertion_term, elaborate_node, ElaborateError,
    ElaborateErrorKind, ElaboratedTerm,
};
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::reader::{Items, Node, NodeKind, SExpr, SourceSpan, Syntax, TokenKind, TokenRef};
use crate::session::{
    AssertionId, NamedCoreAccessError, PreparedCheck, QueryAssumption, Session, SessionError,
};
use crate::term::{Declaration, Sort};

/// A located rejected SMT-LIB command.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CommandError {
    pub source: Box<SourceSpan>,
    pub span: SourceSpan,
    pub command: Option<String>,
    pub kind: CommandErrorKind,
}

/// Why a selected command was rejected.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CommandErrorKind {
    DepthExceeded { limit: usize },
    Malformed,
    InvalidSymbol,
    InvalidSort,
    InvalidNumeral,
    InvalidValue,
    UnsupportedCommand(String),
    UnsupportedLogic(String),
    UnsupportedSortArity(usize),
    UnsupportedOption(String),
    UnsupportedInfo(String),
    DuplicateName(String),
    Session(SessionError),
    NamedCore(NamedCoreAccessError),
    Elaborate(Box<ElaborateError>),
    Definition(Box<DefinitionError>),
}

/// One command's accepted effect or request, with its complete source location.
#[derive(Debug)]
pub struct CommandOutcome {
    pub span: SourceSpan,
    pub kind: CommandOutcomeKind,
}

/// Immediate input mutation or deferred command dispatch.
#[derive(Debug)]
pub enum CommandOutcomeKind {
    Applied(AppliedCommand),
    Request(CommandRequest),
}

/// An input-state operation already applied to the session.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AppliedCommand {
    DeclareSort(Sort),
    DefineSort(Sort),
    Declare(Declaration),
    DefineFun(DefinitionId),
    Assert(AssertionId),
    Push,
    Pop,
    Reset,
    ResetAssertions,
}

/// A validated request for the later protocol dispatcher.
#[derive(Debug)]
pub enum CommandRequest {
    SetLogic(Logic),
    Check(PreparedCheck),
    GetModel,
    GetValue(Vec<ElaboratedTerm>),
    GetValueReadback(Vec<SExpr>),
    SetOption(OptionSetting),
    GetOption(OptionName),
    SetInfo(InfoSetting),
    GetInfo(InfoFlag),
    Exit,
}

/// Selected option keys whose runtime state belongs to the dispatcher.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OptionName {
    PrintSuccess,
    ProduceModels,
    GlobalDeclarations,
    Timeout,
}

/// A validated selected option update.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OptionSetting {
    PrintSuccess(bool),
    ProduceModels(bool),
    GlobalDeclarationsFalse,
    TimeoutMillis(u64),
}

/// The expected status written by the script author.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExpectedStatus {
    Sat,
    Unsat,
    Unknown,
}

/// Selected benchmark metadata, carried without affecting solver results.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InfoSetting {
    Ignored,
    SmtLibVersion(String),
    Source(String),
    Category(String),
    Status(ExpectedStatus),
    License(String),
}

/// Selected solver-information requests.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InfoFlag {
    Name,
    Version,
    ReasonUnknown,
    AllStatistics,
}

/// Whether an accepted assertion keeps its textual lowering record.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SourceRecords {
    /// The assertion carries its [`ElaboratedTerm`] into later query snapshots.
    #[default]
    Retained,
    /// Only the lowered term is kept; responses and errors are unchanged.
    Omitted,
}

enum CheckAssumingFailure {
    Command(CommandError),
    Stopped(PreparedCheck),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NamedCoreCommand {
    SetProduceUnsatCores(bool),
    GetProduceUnsatCores,
    GetUnsatCore,
}

#[allow(
    dead_code,
    reason = "Named-core command parsing is exercised before the CLI exposes unsat cores."
)]
pub(crate) fn parse_named_core_command(root: Node<'_>) -> Result<NamedCoreCommand, CommandError> {
    let forms = items(root, root, None)?;
    let head = forms
        .first()
        .ok_or_else(|| error(root, root.span(), None, CommandErrorKind::Malformed))?;
    let head = atom(root, head, "")?;
    let command = head.text();
    if head.kind() != TokenKind::Reserved {
        return Err(error(
            root,
            head.span(),
            Some(command),
            CommandErrorKind::UnsupportedCommand(command.to_owned()),
        ));
    }
    match command {
        "get-unsat-core" => {
            arity(root, command, forms.len(), 1)?;
            Ok(NamedCoreCommand::GetUnsatCore)
        }
        "set-option" | "get-option" => {
            arity(
                root,
                command,
                forms.len(),
                if command == "set-option" { 3 } else { 2 },
            )?;
            let key = keyword(root, forms.get(1), command)?;
            if key.text() != ":produce-unsat-cores" {
                return Err(error(
                    root,
                    key.span(),
                    Some(command),
                    CommandErrorKind::UnsupportedOption(key.text().to_owned()),
                ));
            }
            if command == "set-option" {
                Ok(NamedCoreCommand::SetProduceUnsatCores(bool_value(
                    root,
                    forms.get(2),
                    command,
                )?))
            } else {
                Ok(NamedCoreCommand::GetProduceUnsatCores)
            }
        }
        _ => Err(error(
            root,
            head.span(),
            Some(command),
            CommandErrorKind::UnsupportedCommand(command.to_owned()),
        )),
    }
}

fn error(
    root: Node<'_>,
    span: SourceSpan,
    command: Option<&str>,
    kind: CommandErrorKind,
) -> CommandError {
    CommandError {
        source: Box::new(root.span()),
        span,
        command: command.map(str::to_owned),
        kind,
    }
}

#[inline]
fn items<'a>(
    root: Node<'_>,
    form: Node<'a>,
    command: Option<&str>,
) -> Result<Items<'a>, CommandError> {
    match form.kind() {
        NodeKind::List(items) => Ok(items),
        NodeKind::Atom(_) => Err(error(
            root,
            form.span(),
            command,
            CommandErrorKind::Malformed,
        )),
    }
}

#[inline]
fn atom<'a>(root: Node<'_>, form: Node<'a>, command: &str) -> Result<TokenRef<'a>, CommandError> {
    match form.kind() {
        NodeKind::Atom(token) => Ok(token),
        NodeKind::List(_) => Err(error(
            root,
            form.span(),
            Some(command),
            CommandErrorKind::Malformed,
        )),
    }
}

#[inline]
fn arity(root: Node<'_>, command: &str, len: usize, expected: usize) -> Result<(), CommandError> {
    if len == expected {
        Ok(())
    } else {
        Err(error(
            root,
            root.span(),
            Some(command),
            CommandErrorKind::Malformed,
        ))
    }
}

/// Validates command framing before a protocol or logic route can change state.
pub fn validate_shape(root: Node<'_>) -> Result<(), CommandError> {
    let forms = items(root, root, None)?;
    let Some(head) = forms.first() else {
        return Err(error(root, root.span(), None, CommandErrorKind::Malformed));
    };
    let head = atom(root, head, "command")?;
    let command = head.text();
    if !matches!(head.kind(), TokenKind::Reserved | TokenKind::SimpleSymbol) {
        return Err(error(
            root,
            head.span(),
            None,
            CommandErrorKind::InvalidSymbol,
        ));
    }
    let expected = match command {
        "check-sat" | "get-model" | "get-unsat-core" | "get-proof" | "get-assertions"
        | "get-assignment" | "reset" | "reset-assertions" | "exit" => 1,
        "set-logic" | "assert" | "push" | "pop" | "check-sat-assuming" | "get-value"
        | "get-option" | "get-info" | "echo" => 2,
        "set-option" | "declare-sort" | "declare-const" | "declare-datatype"
        | "declare-datatypes" | "define-funs-rec" => 3,
        "declare-fun" | "define-sort" | "define-const" => 4,
        "define-fun" | "define-fun-rec" => 5,
        "set-info" => {
            if !(2..=3).contains(&forms.len()) {
                return Err(error(
                    root,
                    root.span(),
                    Some(command),
                    CommandErrorKind::Malformed,
                ));
            }
            keyword(root, forms.get(1), command)?;
            return Ok(());
        }
        _ => return Ok(()),
    };
    arity(root, command, forms.len(), expected)?;
    match command {
        "set-logic" => {
            symbol(root, forms.get(1), command)?;
        }
        "push" | "pop" => {
            numeral(root, forms.get(1), command)?;
        }
        "set-option" | "get-option" | "get-info" => {
            keyword(root, forms.get(1), command)?;
        }
        "get-value" | "check-sat-assuming" => {
            let terms = items(root, forms.get(1), Some(command))?;
            if command == "get-value" && terms.is_empty() {
                return Err(error(
                    root,
                    root.span(),
                    Some(command),
                    CommandErrorKind::Malformed,
                ));
            }
        }
        _ => {}
    }
    Ok(())
}

#[inline]
fn symbol<'a>(root: Node<'_>, form: Node<'a>, command: &str) -> Result<TokenRef<'a>, CommandError> {
    let token = atom(root, form, command)?;
    if !matches!(
        token.kind(),
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
    ) || token.text().starts_with(['.', '@'])
    {
        return Err(error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::InvalidSymbol,
        ));
    }
    Ok(token)
}

fn keyword<'a>(
    root: Node<'_>,
    form: Node<'a>,
    command: &str,
) -> Result<TokenRef<'a>, CommandError> {
    let token = atom(root, form, command)?;
    if token.kind() != TokenKind::Keyword {
        return Err(error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::Malformed,
        ));
    }
    Ok(token)
}

fn numeral(root: Node<'_>, form: Node<'_>, command: &str) -> Result<usize, CommandError> {
    let token = atom(root, form, command)?;
    if token.kind() != TokenKind::Numeral {
        return Err(error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::InvalidNumeral,
        ));
    }
    token.text().parse().map_err(|_| {
        error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::InvalidNumeral,
        )
    })
}

fn sort(
    root: Node<'_>,
    form: Node<'_>,
    command: &str,
    session: &mut Session,
) -> Result<Sort, CommandError> {
    if session.config().logic == Logic::QfAx && matches!(form.kind(), NodeKind::List(_)) {
        return session
            .elaborate_array_sort(&form.to_sexpr())
            .map_err(|failure| {
                error(
                    root,
                    failure.span.clone(),
                    Some(command),
                    CommandErrorKind::Definition(Box::new(failure)),
                )
            });
    }
    let token = atom(root, form, command)?;
    if !matches!(
        token.kind(),
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
    ) {
        return Err(error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::InvalidSort,
        ));
    }
    session.lookup_sort(token.text()).map_err(|failure| {
        error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::Session(failure),
        )
    })
}

fn option_name(root: Node<'_>, form: Node<'_>, command: &str) -> Result<OptionName, CommandError> {
    let token = keyword(root, form, command)?;
    match token.text() {
        ":print-success" => Ok(OptionName::PrintSuccess),
        ":produce-models" => Ok(OptionName::ProduceModels),
        ":global-declarations" => Ok(OptionName::GlobalDeclarations),
        ":timeout" => Ok(OptionName::Timeout),
        _ => Err(error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::UnsupportedOption(token.text().to_owned()),
        )),
    }
}

fn bool_value(root: Node<'_>, form: Node<'_>, command: &str) -> Result<bool, CommandError> {
    let token = atom(root, form, command)?;
    if token.kind() == TokenKind::SimpleSymbol {
        match token.text() {
            "true" => return Ok(true),
            "false" => return Ok(false),
            _ => {}
        }
    }
    Err(error(
        root,
        token.span(),
        Some(command),
        CommandErrorKind::InvalidValue,
    ))
}

fn contains_result_value(form: Node<'_>) -> bool {
    let mut pending = vec![form];
    while let Some(current) = pending.pop() {
        match current.kind() {
            NodeKind::Atom(token) if token.text().starts_with('@') => return true,
            NodeKind::List(items) => {
                if matches!(items.first().map(Node::kind), Some(NodeKind::Atom(token)) if token.text() == "as")
                {
                    return true;
                }
                pending.extend(items.iter());
            }
            NodeKind::Atom(_) => {}
        }
    }
    false
}

fn info_setting(root: Node<'_>, forms: Items<'_>) -> Result<InfoSetting, CommandError> {
    let command = "set-info";
    if forms.len() != 2 {
        arity(root, command, forms.len(), 3)?;
    }
    let key = keyword(root, forms.get(1), command)?;
    if !matches!(
        key.text(),
        ":smt-lib-version" | ":source" | ":category" | ":license" | ":status"
    ) {
        return Ok(InfoSetting::Ignored);
    }
    arity(root, command, forms.len(), 3)?;
    let token = atom(root, forms.get(2), command)?;
    match key.text() {
        ":smt-lib-version" if token.kind() == TokenKind::Decimal => {
            Ok(InfoSetting::SmtLibVersion(token.text().to_owned()))
        }
        ":source" if matches!(token.kind(), TokenKind::String | TokenKind::QuotedSymbol) => {
            Ok(InfoSetting::Source(token.text().to_owned()))
        }
        // Benchmarks use values beyond the classic three (SMT-LIB 2019 CLEARSY files say "academic").
        ":category" if token.kind() == TokenKind::String => {
            Ok(InfoSetting::Category(token.text().to_owned()))
        }
        ":license" if token.kind() == TokenKind::String => {
            Ok(InfoSetting::License(token.text().to_owned()))
        }
        ":status" if token.kind() == TokenKind::SimpleSymbol => match token.text() {
            "sat" => Ok(InfoSetting::Status(ExpectedStatus::Sat)),
            "unsat" => Ok(InfoSetting::Status(ExpectedStatus::Unsat)),
            "unknown" => Ok(InfoSetting::Status(ExpectedStatus::Unknown)),
            _ => Err(error(
                root,
                token.span(),
                Some(command),
                CommandErrorKind::InvalidValue,
            )),
        },
        ":smt-lib-version" | ":source" | ":category" | ":license" | ":status" => Err(error(
            root,
            token.span(),
            Some(command),
            CommandErrorKind::InvalidValue,
        )),
        _ => Ok(InfoSetting::Ignored),
    }
}

fn map_elaborate(root: Node<'_>, command: &str, failure: ElaborateError) -> CommandError {
    error(
        root,
        failure.span.clone(),
        Some(command),
        CommandErrorKind::Elaborate(Box::new(failure)),
    )
}

fn map_session(
    root: Node<'_>,
    command: &str,
    span: SourceSpan,
    failure: SessionError,
) -> CommandError {
    error(
        root,
        span,
        Some(command),
        CommandErrorKind::Session(failure),
    )
}

/// Validates one complete located form and applies or returns its typed operation.
pub fn execute(
    session: &mut Session,
    form: SExpr,
    limits: CheckLimits,
) -> Result<CommandOutcome, CommandError> {
    execute_with_reset_config(session, form, limits, SessionConfig::default())
}

/// Executes one command with the configuration restored by a full reset.
pub fn execute_with_reset_config(
    session: &mut Session,
    form: SExpr,
    limits: CheckLimits,
    reset_config: SessionConfig,
) -> Result<CommandOutcome, CommandError> {
    let syntax = Syntax::from_tree(&form);
    let kind = execute_node(
        session,
        syntax.root(),
        limits,
        reset_config,
        SourceRecords::Retained,
    )?;
    Ok(CommandOutcome {
        span: form.span,
        kind,
    })
}

fn execute_define_sort(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
) -> Result<CommandOutcomeKind, CommandError> {
    let command = "define-sort";
    arity(root, command, forms.len(), 4)?;
    let name = symbol(root, forms.get(1), command)?;
    let parameters = items(root, forms.get(2), Some(command))?;
    if !parameters.is_empty() {
        return Err(error(
            root,
            forms.get(2).span(),
            Some(command),
            CommandErrorKind::UnsupportedSortArity(parameters.len()),
        ));
    }
    if session.config().logic == Logic::QfAx && session.lookup_sort(name.text()).is_ok() {
        return Err(map_session(
            root,
            command,
            name.span(),
            SessionError::DuplicateSort(name.text().to_owned()),
        ));
    }
    let target = sort(root, forms.get(3), command, session)?;
    let defined = session
        .define_sort(name.text(), target)
        .map_err(|failure| map_session(root, command, name.span(), failure))?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::DefineSort(
        defined,
    )))
}

fn preflight_array_declaration(
    session: &Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<(), CommandError> {
    let constant = command == "declare-const";
    arity(root, command, forms.len(), if constant { 3 } else { 4 })?;
    let name = symbol(root, forms.get(1), command)?;
    if session.function_symbol(name.text()).is_some()
        || crate::definition::is_core_name(name.text())
    {
        return Err(map_session(
            root,
            command,
            name.span(),
            SessionError::DuplicateDeclaration(name.text().to_owned()),
        ));
    }
    if session.has_assertion_named(name.text()) {
        return Err(error(
            root,
            name.span(),
            Some(command),
            CommandErrorKind::DuplicateName(name.text().to_owned()),
        ));
    }
    let validate = |form: Node<'_>| {
        session
            .validate_array_sort_form(&form.to_sexpr())
            .map_err(|failure| {
                error(
                    root,
                    failure.span.clone(),
                    Some(command),
                    CommandErrorKind::Definition(Box::new(failure)),
                )
            })
    };
    if !constant {
        for form in items(root, forms.get(2), Some(command))?.iter() {
            validate(form)?;
        }
    }
    validate(forms.get(if constant { 2 } else { 3 }))
}

#[inline(never)]
fn execute_set_logic(root: Node<'_>, forms: Items<'_>) -> Result<CommandOutcomeKind, CommandError> {
    let command = "set-logic";
    arity(root, command, forms.len(), 2)?;
    let logic = atom(root, forms.get(1), command)?;
    let admitted = if matches!(
        logic.kind(),
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
    ) {
        match logic.text() {
            "QF_UF" => Some(Logic::QfUf),
            "QF_BV" => Some(Logic::QfBv),
            "QF_UFBV" | "QF_UFBVLIA" => Some(Logic::QfUfBv),
            "QF_ABV" => Some(Logic::QfAbv),
            "QF_AUFBV" | "QF_AUFBVLIA" | "QF_AUFBVNIA" => Some(Logic::QfAufbv),
            "BV" => Some(Logic::Bv),
            "UFBV" => Some(Logic::UfBv),
            "AUFBV" => Some(Logic::Aufbv),
            "UF" => Some(Logic::Uf),
            _ => None,
        }
    } else {
        None
    };
    let Some(admitted) = admitted else {
        return Err(error(
            root,
            logic.span(),
            Some(command),
            CommandErrorKind::UnsupportedLogic(logic.text().to_owned()),
        ));
    };
    Ok(CommandOutcomeKind::Request(CommandRequest::SetLogic(
        admitted,
    )))
}

/// Executes one borrowed command under an assertion record policy; the operation spans
/// the whole command.
pub fn execute_node(
    session: &mut Session,
    root: Node<'_>,
    limits: CheckLimits,
    reset_config: SessionConfig,
    records: SourceRecords,
) -> Result<CommandOutcomeKind, CommandError> {
    if let NodeKind::List(forms) = root.kind() {
        if let Some(head) = forms.first() {
            if let NodeKind::Atom(head) = head.kind() {
                if head.kind() == TokenKind::Reserved {
                    let command = head.text();
                    let arrays = session.config().logic == Logic::QfAx;
                    match command {
                        "set-logic" if forms.len() == 2 => {
                            if matches!(forms.get(1).kind(), NodeKind::Atom(token)
                                if matches!(token.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) && token.text() == "QF_AX")
                            {
                                return Ok(CommandOutcomeKind::Request(CommandRequest::SetLogic(
                                    Logic::QfAx,
                                )));
                            }
                        }
                        "get-unsat-core" if arrays => {
                            arity(root, command, forms.len(), 1)?;
                            return Err(error(
                                root,
                                root.span(),
                                Some(command),
                                CommandErrorKind::NamedCore(
                                    NamedCoreAccessError::UnsupportedArrayLogic,
                                ),
                            ));
                        }
                        "set-option" if arrays && forms.len() == 3 => {
                            if keyword(root, forms.get(1), command)?.text()
                                == ":produce-unsat-cores"
                            {
                                bool_value(root, forms.get(2), command)?;
                                return Err(map_session(
                                    root,
                                    command,
                                    forms.get(1).span(),
                                    SessionError::UnsupportedArrayUnsatCores,
                                ));
                            }
                        }
                        "declare-const" | "declare-fun" if arrays => {
                            preflight_array_declaration(session, root, forms, command)?;
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    execute_uf_node(session, root, limits, reset_config, records)
}

/// Executes the QF_UF path; callers handle other logic admission separately.
#[doc(hidden)]
pub fn execute_uf_node(
    session: &mut Session,
    root: Node<'_>,
    limits: CheckLimits,
    reset_config: SessionConfig,
    records: SourceRecords,
) -> Result<CommandOutcomeKind, CommandError> {
    #[cfg(feature = "test-panic-injection")]
    crate::panic_injection::inject("elaboration");
    let NodeKind::List(forms) = root.kind() else {
        return Err(error(root, root.span(), None, CommandErrorKind::Malformed));
    };
    let Some(head) = forms.first() else {
        return Err(error(root, root.span(), None, CommandErrorKind::Malformed));
    };
    let NodeKind::Atom(head) = head.kind() else {
        return Err(error(
            root,
            head.span(),
            Some(""),
            CommandErrorKind::Malformed,
        ));
    };
    if head.kind() != TokenKind::Reserved {
        return Err(error(
            root,
            head.span(),
            Some(head.text()),
            CommandErrorKind::UnsupportedCommand(head.text().to_owned()),
        ));
    }
    let command = head.text();
    #[cfg(feature = "test-panic-injection")]
    match command {
        "get-unsat-core" => crate::panic_injection::inject("core"),
        "get-proof" => crate::panic_injection::inject("artifact"),
        _ => {}
    }
    if session.config().logic.is_bit_vector() {
        if let Some(outcome) = bit_vector::dispatch_declaration(session, root, forms, command) {
            return outcome;
        }
    }
    let kind = match command {
        "set-logic" => execute_set_logic(root, forms)?,
        "declare-sort" => return execute_declare_sort(session, root, forms, command),
        "define-sort" => return execute_define_sort(session, root, forms),
        "declare-const" | "declare-fun" => return execute_declare(session, root, forms, command),
        "define-fun" => return execute_define_fun(session, root, forms, command),
        "assert" => return execute_assert(session, root, forms, command, records),
        "push" | "pop" => return execute_push_pop(session, root, forms, command),
        "reset" => return execute_reset(session, root, forms, command, reset_config),
        "reset-assertions" => return execute_reset_assertions(session, root, forms, command),
        "check-sat" => return execute_check_sat(session, root, forms, command, limits),
        "check-sat-assuming" => {
            return execute_check_sat_assuming(session, root, forms, command, limits)
        }
        "get-model" => {
            arity(root, command, forms.len(), 1)?;
            CommandOutcomeKind::Request(CommandRequest::GetModel)
        }
        "get-value" => return execute_get_value(session, root, forms, command),
        "set-option" => return execute_set_option(root, forms, command),
        "get-option" => {
            arity(root, command, forms.len(), 2)?;
            CommandOutcomeKind::Request(CommandRequest::GetOption(option_name(
                root,
                forms.get(1),
                command,
            )?))
        }
        "set-info" => {
            CommandOutcomeKind::Request(CommandRequest::SetInfo(info_setting(root, forms)?))
        }
        "get-info" => return execute_get_info(root, forms, command),
        "exit" => {
            arity(root, command, forms.len(), 1)?;
            CommandOutcomeKind::Request(CommandRequest::Exit)
        }
        _ => {
            return Err(error(
                root,
                head.span(),
                Some(command),
                CommandErrorKind::UnsupportedCommand(command.to_owned()),
            ))
        }
    };
    Ok(kind)
}

/// Executes `declare-sort`: a nullary sort.
fn execute_declare_sort(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 3)?;
    let name = symbol(root, forms.get(1), command)?;
    let count = numeral(root, forms.get(2), command)?;
    if count != 0 {
        return Err(error(
            root,
            forms.get(2).span(),
            Some(command),
            CommandErrorKind::UnsupportedSortArity(count),
        ));
    }
    let declared = session
        .declare_sort(name.text())
        .map_err(|failure| map_session(root, command, name.span(), failure))?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::DeclareSort(
        declared,
    )))
}

/// Executes `declare-const` and `declare-fun`.
fn execute_declare(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    let (name, arguments, result) = if command == "declare-const" {
        arity(root, command, forms.len(), 3)?;
        (
            symbol(root, forms.get(1), command)?,
            Vec::new(),
            sort(root, forms.get(2), command, session)?,
        )
    } else {
        arity(root, command, forms.len(), 4)?;
        let name = symbol(root, forms.get(1), command)?;
        let argument_forms = items(root, forms.get(2), Some(command))?;
        let mut arguments = Vec::with_capacity(argument_forms.len());
        for item in argument_forms.iter() {
            arguments.push(sort(root, item, command, session)?);
        }
        (name, arguments, sort(root, forms.get(3), command, session)?)
    };
    if session.has_assertion_named(name.text()) {
        return Err(error(
            root,
            name.span(),
            Some(command),
            CommandErrorKind::DuplicateName(name.text().to_owned()),
        ));
    }
    let declaration = session
        .declare_name(name.text(), &arguments, result)
        .map_err(|failure| map_session(root, command, name.span(), failure))?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::Declare(
        declaration,
    )))
}

/// Executes `define-fun`.
fn execute_define_fun(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 5)?;
    let name = symbol(root, forms.get(1), command)?;
    if session.has_assertion_named(name.text()) {
        return Err(error(
            root,
            name.span(),
            Some(command),
            CommandErrorKind::DuplicateName(name.text().to_owned()),
        ));
    }
    let id = define_fun_node(session, root).map_err(|failure| {
        error(
            root,
            failure.span.clone(),
            Some(command),
            CommandErrorKind::Definition(Box::new(failure)),
        )
    })?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::DefineFun(id)))
}

/// Executes `assert` under the assertion record policy.
fn execute_assert(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
    records: SourceRecords,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 2)?;
    let body = forms.get(1);
    if session.config().logic.is_quantified_bit_vector() {
        if let Err(reason) = session.command_control().poll() {
            return session
                .withhold_assertion(crate::session::UnknownReason::Stopped(reason))
                .map(|id| CommandOutcomeKind::Applied(AppliedCommand::Assert(id)))
                .map_err(|failure| map_session(root, command, body.span(), failure));
        }
    }
    session
        .with_command_terms(|session| {
            let elaborated = match records {
                SourceRecords::Retained => elaborate_assertion_node(session, body)
                    .map(|(source, name)| (source.term, Some(source), name)),
                SourceRecords::Omitted => {
                    elaborate_assertion_term(session, body).map(|(term, name)| (term, None, name))
                }
            };
            let (term, source, name) = match elaborated {
                Ok(elaborated) => elaborated,
                // A resource stop is not an input error: the assertion is withheld and checks answer unknown.
                Err(ElaborateError {
                    kind: ElaborateErrorKind::ResourceLimit(reason),
                    ..
                }) => {
                    return session
                        .withhold_assertion(reason)
                        .map_err(|failure| map_session(root, command, body.span(), failure));
                }
                Err(ElaborateError {
                    kind:
                        ElaborateErrorKind::Session(SessionError::Term(
                            crate::term::TermError::IdentityExhausted(
                                crate::term::IdentityKind::Term,
                            ),
                        )),
                    ..
                }) => {
                    return session
                        .withhold_assertion(crate::session::UnknownReason::Stopped(
                            crate::check_control::StopReason::ResourceExhausted(
                                crate::check_control::ResourceKind::Memory,
                            ),
                        ))
                        .map_err(|failure| map_session(root, command, body.span(), failure));
                }
                Err(failure) => return Err(map_elaborate(root, command, failure)),
            };
            if let Some(name) = &name {
                let collision = name.starts_with(['.', '@'])
                    || crate::definition::is_core_name(name)
                    || session.function_symbol(name).is_some()
                    || session.has_assertion_named(name);
                if collision {
                    return Err(error(
                        root,
                        body.span(),
                        Some(command),
                        CommandErrorKind::DuplicateName(name.clone()),
                    ));
                }
            }
            match source {
                Some(source) => session.assert_elaborated(source, name),
                None => session.assert(term, name),
            }
            .map_err(|failure| map_session(root, command, body.span(), failure))
        })
        .map(|id| CommandOutcomeKind::Applied(AppliedCommand::Assert(id)))
}

/// Executes `push` and `pop`.
fn execute_push_pop(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 2)?;
    let count = numeral(root, forms.get(1), command)?;
    Ok(if command == "push" {
        session
            .push(count)
            .map_err(|failure| map_session(root, command, forms.get(1).span(), failure))?;
        CommandOutcomeKind::Applied(AppliedCommand::Push)
    } else {
        session
            .pop(count)
            .map_err(|failure| map_session(root, command, forms.get(1).span(), failure))?;
        CommandOutcomeKind::Applied(AppliedCommand::Pop)
    })
}

/// Executes `reset` with the configuration a reset restores.
fn execute_reset(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
    reset_config: SessionConfig,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 1)?;
    session
        .reset_with_config(reset_config)
        .map_err(|failure| map_session(root, command, root.span(), failure))?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::Reset))
}

/// Executes `reset-assertions`.
fn execute_reset_assertions(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 1)?;
    session
        .reset_assertions()
        .map_err(|failure| map_session(root, command, root.span(), failure))?;
    Ok(CommandOutcomeKind::Applied(AppliedCommand::ResetAssertions))
}

/// Prepares `check-sat`.
fn execute_check_sat(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
    limits: CheckLimits,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 1)?;
    let prepared = session
        .prepare_controlled_query_inputs(&[], limits)
        .map_err(|failure| map_session(root, command, root.span(), failure))?;
    Ok(CommandOutcomeKind::Request(CommandRequest::Check(prepared)))
}

/// Prepares `check-sat-assuming` with its elaborated assumptions.
fn execute_check_sat_assuming(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
    limits: CheckLimits,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 2)?;
    let assumptions = items(root, forms.get(1), Some(command))?;
    let prepared = session.with_command_terms(|session| {
        let sources = assumptions
            .iter()
            .map(|item| {
                elaborate_node(session, item)
                    .map_err(|failure| map_elaborate(root, command, failure))
            })
            .collect::<Result<Vec<_>, _>>()
            .map_err(CheckAssumingFailure::Command)?;
        let inputs = sources
            .iter()
            .map(QueryAssumption::Textual)
            .collect::<Vec<_>>();
        let prepared = session
            .prepare_controlled_query_inputs(&inputs, limits)
            .map_err(|failure| {
                CheckAssumingFailure::Command(map_session(
                    root,
                    command,
                    forms.get(1).span(),
                    failure,
                ))
            })?;
        if prepared.stop_reason().is_some() {
            Err(CheckAssumingFailure::Stopped(prepared))
        } else {
            Ok(prepared)
        }
    });
    let prepared = match prepared {
        Ok(prepared) | Err(CheckAssumingFailure::Stopped(prepared)) => prepared,
        Err(CheckAssumingFailure::Command(error)) => return Err(error),
    };
    Ok(CommandOutcomeKind::Request(CommandRequest::Check(prepared)))
}

/// Requests `get-value`: elaborated terms, or the readback of result values.
fn execute_get_value(
    session: &mut Session,
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 2)?;
    let values = items(root, forms.get(1), Some(command))?;
    if values.is_empty() {
        return Err(error(
            root,
            forms.get(1).span(),
            Some(command),
            CommandErrorKind::Malformed,
        ));
    }
    Ok(if values.iter().any(contains_result_value) {
        CommandOutcomeKind::Request(CommandRequest::GetValueReadback(
            values.iter().map(Node::to_sexpr).collect(),
        ))
    } else {
        let terms = session.with_command_terms(|session| {
            values
                .iter()
                .map(|item| {
                    elaborate_node(session, item)
                        .map_err(|failure| map_elaborate(root, command, failure))
                })
                .collect::<Result<Vec<_>, _>>()
        })?;
        CommandOutcomeKind::Request(CommandRequest::GetValue(terms))
    })
}

/// Requests `set-option` for a selected option key.
fn execute_set_option(
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 3)?;
    let key = option_name(root, forms.get(1), command)?;
    let setting = match key {
        OptionName::PrintSuccess => {
            OptionSetting::PrintSuccess(bool_value(root, forms.get(2), command)?)
        }
        OptionName::ProduceModels => {
            OptionSetting::ProduceModels(bool_value(root, forms.get(2), command)?)
        }
        OptionName::GlobalDeclarations => {
            if bool_value(root, forms.get(2), command)? {
                return Err(error(
                    root,
                    forms.get(2).span(),
                    Some(command),
                    CommandErrorKind::UnsupportedOption(String::from(":global-declarations true")),
                ));
            }
            OptionSetting::GlobalDeclarationsFalse
        }
        OptionName::Timeout => {
            let count = numeral(root, forms.get(2), command)?;
            let millis = u64::try_from(count).map_err(|_| {
                error(
                    root,
                    forms.get(2).span(),
                    Some(command),
                    CommandErrorKind::InvalidNumeral,
                )
            })?;
            OptionSetting::TimeoutMillis(millis)
        }
    };
    Ok(CommandOutcomeKind::Request(CommandRequest::SetOption(
        setting,
    )))
}

/// Requests `get-info` for a selected flag.
fn execute_get_info(
    root: Node<'_>,
    forms: Items<'_>,
    command: &str,
) -> Result<CommandOutcomeKind, CommandError> {
    arity(root, command, forms.len(), 2)?;
    let key = keyword(root, forms.get(1), command)?;
    let flag = match key.text() {
        ":name" => InfoFlag::Name,
        ":version" => InfoFlag::Version,
        ":reason-unknown" => InfoFlag::ReasonUnknown,
        ":all-statistics" => InfoFlag::AllStatistics,
        _ => {
            return Err(error(
                root,
                key.span(),
                Some(command),
                CommandErrorKind::UnsupportedInfo(key.text().to_owned()),
            ))
        }
    };
    Ok(CommandOutcomeKind::Request(CommandRequest::GetInfo(flag)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reader::{ReadOutcome, SExprReader};

    fn form(text: &str) -> SExpr {
        let mut reader = SExprReader::new("named-core.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            other => panic!("expected form, got {other:?}"),
        }
    }

    #[test]
    fn internal_named_core_commands_validate_without_public_admission() {
        for (text, expected) in [
            ("(get-unsat-core)", NamedCoreCommand::GetUnsatCore),
            (
                "(get-option :produce-unsat-cores)",
                NamedCoreCommand::GetProduceUnsatCores,
            ),
            (
                "(set-option :produce-unsat-cores true)",
                NamedCoreCommand::SetProduceUnsatCores(true),
            ),
            (
                "(set-option :produce-unsat-cores false)",
                NamedCoreCommand::SetProduceUnsatCores(false),
            ),
        ] {
            let form = form(text);
            let syntax = Syntax::from_tree(&form);
            assert_eq!(parse_named_core_command(syntax.root()), Ok(expected));
            let mut session = Session::new();
            let generation = session.query_generation();
            let error = execute(&mut session, form, CheckLimits::default()).unwrap_err();
            assert!(matches!(
                error.kind,
                CommandErrorKind::UnsupportedCommand(_) | CommandErrorKind::UnsupportedOption(_)
            ));
            assert_eq!(session.query_generation(), generation);
            assert!(!session.produce_unsat_cores());
        }
    }

    #[test]
    fn internal_named_core_commands_reject_malformed_forms() {
        for (text, expected) in [
            ("()", CommandErrorKind::Malformed),
            ("get-unsat-core", CommandErrorKind::Malformed),
            ("(get-unsat-core extra)", CommandErrorKind::Malformed),
            (
                "(set-option :produce-unsat-cores)",
                CommandErrorKind::Malformed,
            ),
            (
                "(get-option :produce-unsat-cores extra)",
                CommandErrorKind::Malformed,
            ),
            (
                "(set-option :produce-unsat-cores 1)",
                CommandErrorKind::InvalidValue,
            ),
            (
                "(set-option :produce-unsat-cores |true|)",
                CommandErrorKind::InvalidValue,
            ),
            (
                "(get-option produce-unsat-cores)",
                CommandErrorKind::Malformed,
            ),
            (
                "(get-option :produce-models)",
                CommandErrorKind::UnsupportedOption(":produce-models".to_owned()),
            ),
            (
                "(|get-unsat-core|)",
                CommandErrorKind::UnsupportedCommand("get-unsat-core".to_owned()),
            ),
        ] {
            let form = form(text);
            let syntax = Syntax::from_tree(&form);
            let error = parse_named_core_command(syntax.root()).unwrap_err();
            assert_eq!(error.kind, expected, "{text}");
            assert_eq!(*error.source, form.span);
        }
    }

    #[test]
    fn check_sat_rejects_extra_argument_without_changing_session() {
        let mut session = Session::new();
        for text in [
            "(declare-sort S 0)",
            "(declare-const p Bool)",
            "(assert (! p :named kept))",
            "(push 1)",
            "(declare-const scoped S)",
        ] {
            execute(&mut session, form(text), CheckLimits::default()).unwrap();
        }
        let generation = session.query_generation();
        let stats = session.stats();
        let config = session.config();
        let sort = session.lookup_sort("S").unwrap();
        let declaration = session.lookup_declaration("scoped").unwrap();
        let assertions = session.assertions().map(|a| a.id).collect::<Vec<_>>();
        let input = form("(check-sat x)");
        let span = input.span.clone();

        let error = execute(&mut session, input, CheckLimits::default()).unwrap_err();

        assert_eq!(
            error,
            CommandError {
                source: Box::new(span.clone()),
                span,
                command: Some("check-sat".to_owned()),
                kind: CommandErrorKind::Malformed,
            }
        );
        assert_eq!(session.query_generation(), generation);
        assert_eq!(session.stats(), stats);
        assert_eq!(session.config(), config);
        assert_eq!(session.lookup_sort("S").unwrap(), sort);
        assert_eq!(session.lookup_declaration("scoped").unwrap(), declaration);
        assert_eq!(
            session.assertions().map(|a| a.id).collect::<Vec<_>>(),
            assertions
        );
        assert!(session.has_assertion_named("kept"));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn reset_preserves_the_supplied_nondefault_configuration() {
        let reset_config = SessionConfig {
            proof_mode: crate::query::ProofMode::Enabled,
            ..SessionConfig::default()
        };
        assert_ne!(reset_config, SessionConfig::default());
        let mut session = Session::try_with_config(reset_config).unwrap();
        for text in [
            "(declare-sort S 0)",
            "(declare-const p Bool)",
            "(assert (! p :named kept))",
            "(push 1)",
        ] {
            execute(&mut session, form(text), CheckLimits::default()).unwrap();
        }
        let generation = session.query_generation();

        let outcome = execute_with_reset_config(
            &mut session,
            form("(reset)"),
            CheckLimits::default(),
            reset_config,
        )
        .unwrap();

        assert!(matches!(
            outcome.kind,
            CommandOutcomeKind::Applied(AppliedCommand::Reset)
        ));
        assert_eq!(session.config(), reset_config);
        assert!(session.query_generation() > generation);
        assert_eq!(session.stats().scopes, 1);
        assert_eq!(session.stats().active_assertions, 0);
        assert!(session.lookup_sort("S").is_err());
        assert!(session.lookup_declaration("p").is_err());
        assert!(!session.has_assertion_named("kept"));
    }
}

mod bit_vector;
