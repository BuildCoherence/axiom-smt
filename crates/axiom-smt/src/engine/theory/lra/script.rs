use std::collections::BTreeSet;

use crate::check_control::{CheckControl, StopReason};
use crate::reader::{
    ReadError, ReadOutcome, SExpr, SExprKind, SExprReader, SourceSpan, Token, TokenKind,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScriptLogic {
    Lra,
    Rdl,
    UfLra,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScriptSort {
    Boolean,
    Real,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScriptStatus {
    Sat,
    Unsat,
    Unknown,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ScriptDeclaration {
    pub(super) name: String,
    pub(super) sort: ScriptSort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ScriptDefinition {
    pub(super) name: String,
    pub(super) parameters: Vec<(String, ScriptSort)>,
    pub(super) result: ScriptSort,
    pub(super) body: SExpr,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SourceCommandKind {
    Logic,
    Metadata,
    Option,
    Declaration(usize),
    Definition(usize),
    Assertion(usize),
    CheckSat,
    Observation,
    Exit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct SourceCommand {
    pub(super) kind: SourceCommandKind,
    pub(super) form: SExpr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ScriptPlan {
    pub(super) source: Vec<u8>,
    pub(super) logic: ScriptLogic,
    pub(super) commands: Vec<SourceCommand>,
    pub(super) assertions: Vec<SExpr>,
    pub(super) declarations: Vec<ScriptDeclaration>,
    pub(super) definitions: Vec<ScriptDefinition>,
    pub(super) declared_status: Option<ScriptStatus>,
    pub(super) check_span: SourceSpan,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ScriptRefusal {
    InvalidCommand,
    UnsupportedCommand(String),
    MissingLogic,
    UnsupportedLogic(String),
    MultipleLogic,
    MissingCheckSat,
    MultipleCheckSat,
    StateChangingTail(String),
    IncrementalCommand(String),
    ResetCommand(String),
    AssumptionsUnsupported,
    RecursionUnsupported(String),
    UnsupportedSort(String),
    DuplicateSymbol(String),
    DuplicateParameter(String),
    MalformedArgument(String),
    Arity {
        command: String,
        expected: usize,
        actual: usize,
    },
    UnsupportedMetadata(String),
    DuplicateStatus,
    InvalidStatus,
    UnsupportedOption(String),
    InvalidOptionValue(String),
    ObservationBeforeCheck(String),
    CommandAfterExit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ScriptIncomplete {
    CommandNodeBudget { limit: usize },
    UnsupportedUfCombination,
    ReaderNeedsMore,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ScriptFailure {
    Reader(ReadError),
    Refused {
        reason: ScriptRefusal,
        span: Option<SourceSpan>,
    },
    Incomplete(ScriptIncomplete),
    Stopped(StopReason),
}

fn refusal(form: &SExpr, reason: ScriptRefusal) -> ScriptFailure {
    ScriptFailure::Refused {
        reason,
        span: Some(form.span.clone()),
    }
}

fn absent(reason: ScriptRefusal) -> ScriptFailure {
    ScriptFailure::Refused { reason, span: None }
}

fn token(form: &SExpr) -> Option<&Token> {
    match &form.kind {
        SExprKind::Atom(token) => Some(token),
        SExprKind::List(_) => None,
    }
}

fn plain(form: &SExpr) -> Option<&str> {
    token(form).and_then(|token| {
        matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::Reserved)
            .then_some(token.text.as_str())
    })
}

fn identifier(form: &SExpr, command: &str) -> Result<String, ScriptFailure> {
    token(form)
        .filter(|token| {
            matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            )
        })
        .map(|token| token.text.clone())
        .ok_or_else(|| refusal(form, ScriptRefusal::MalformedArgument(command.into())))
}

fn keyword<'a>(form: &'a SExpr, command: &str) -> Result<&'a str, ScriptFailure> {
    token(form)
        .filter(|token| token.kind == TokenKind::Keyword)
        .map(|token| token.text.as_str())
        .ok_or_else(|| refusal(form, ScriptRefusal::MalformedArgument(command.into())))
}

fn list<'a>(form: &'a SExpr, command: &str) -> Result<&'a [SExpr], ScriptFailure> {
    match &form.kind {
        SExprKind::List(children) => Ok(children),
        SExprKind::Atom(_) => Err(refusal(
            form,
            ScriptRefusal::MalformedArgument(command.into()),
        )),
    }
}

fn sort(form: &SExpr) -> Result<ScriptSort, ScriptFailure> {
    match plain(form) {
        Some("Bool") => Ok(ScriptSort::Boolean),
        Some("Real") => Ok(ScriptSort::Real),
        _ => Err(refusal(
            form,
            ScriptRefusal::UnsupportedSort(
                token(form)
                    .map(|token| token.text.clone())
                    .unwrap_or_else(|| "compound sort".into()),
            ),
        )),
    }
}

fn arity(
    form: &SExpr,
    command: &str,
    arguments: &[SExpr],
    expected: usize,
) -> Result<(), ScriptFailure> {
    if arguments.len() != expected {
        return Err(refusal(
            form,
            ScriptRefusal::Arity {
                command: command.into(),
                expected,
                actual: arguments.len(),
            },
        ));
    }
    Ok(())
}

#[derive(Default)]
struct PlanBuilder {
    logic: Option<ScriptLogic>,
    commands: Vec<SourceCommand>,
    assertions: Vec<SExpr>,
    declarations: Vec<ScriptDeclaration>,
    definitions: Vec<ScriptDefinition>,
    declared_status: Option<ScriptStatus>,
    check_span: Option<SourceSpan>,
    names: BTreeSet<String>,
    exited: bool,
}

impl PlanBuilder {
    fn before_check(&self, form: &SExpr, command: &str) -> Result<(), ScriptFailure> {
        if self.check_span.is_some() {
            return Err(refusal(
                form,
                ScriptRefusal::StateChangingTail(command.into()),
            ));
        }
        Ok(())
    }

    fn semantic(&self, form: &SExpr, command: &str) -> Result<(), ScriptFailure> {
        self.before_check(form, command)?;
        if self.logic.is_none() {
            return Err(refusal(form, ScriptRefusal::MissingLogic));
        }
        Ok(())
    }

    fn bind(&mut self, form: &SExpr, name: &str) -> Result<(), ScriptFailure> {
        if !self.names.insert(name.into()) {
            return Err(refusal(form, ScriptRefusal::DuplicateSymbol(name.into())));
        }
        Ok(())
    }

    fn command(&mut self, form: SExpr) -> Result<(), ScriptFailure> {
        if self.exited {
            return Err(refusal(&form, ScriptRefusal::CommandAfterExit));
        }
        let SExprKind::List(children) = &form.kind else {
            return Err(refusal(&form, ScriptRefusal::InvalidCommand));
        };
        let Some(head) = children.first() else {
            return Err(refusal(&form, ScriptRefusal::InvalidCommand));
        };
        let Some(name) = plain(head) else {
            return Err(refusal(head, ScriptRefusal::InvalidCommand));
        };
        let args = &children[1..];
        let kind = match name {
            "set-logic" => {
                arity(&form, name, args, 1)?;
                if self.logic.is_some() {
                    return Err(refusal(&form, ScriptRefusal::MultipleLogic));
                }
                self.before_check(&form, name)?;
                self.logic = Some(match plain(&args[0]) {
                    Some("QF_LRA") => ScriptLogic::Lra,
                    Some("QF_RDL") => ScriptLogic::Rdl,
                    Some("QF_UFLRA") => ScriptLogic::UfLra,
                    _ => {
                        return Err(refusal(
                            &args[0],
                            ScriptRefusal::UnsupportedLogic(
                                token(&args[0])
                                    .map(|token| token.text.clone())
                                    .unwrap_or_else(|| "compound logic".into()),
                            ),
                        ));
                    }
                });
                SourceCommandKind::Logic
            }
            "set-info" => {
                if args.len() != 1 {
                    arity(&form, name, args, 2)?;
                }
                let key = keyword(&args[0], name)?;
                if key == ":status" {
                    arity(&form, name, args, 2)?;
                    if self.declared_status.is_some() {
                        return Err(refusal(&form, ScriptRefusal::DuplicateStatus));
                    }
                    self.declared_status = Some(match plain(&args[1]) {
                        Some("sat") => ScriptStatus::Sat,
                        Some("unsat") => ScriptStatus::Unsat,
                        Some("unknown") => ScriptStatus::Unknown,
                        _ => return Err(refusal(&args[1], ScriptRefusal::InvalidStatus)),
                    });
                }
                SourceCommandKind::Metadata
            }
            "set-option" => {
                arity(&form, name, args, 2)?;
                self.before_check(&form, name)?;
                let key = keyword(&args[0], name)?;
                match key {
                    ":print-success"
                    | ":produce-models"
                    | ":produce-proofs"
                    | ":produce-unsat-cores"
                    | ":produce-assignments"
                    | ":produce-unsat-assumptions" => {}
                    _ => {
                        return Err(refusal(
                            &args[0],
                            ScriptRefusal::UnsupportedOption(key.into()),
                        ));
                    }
                }
                if !matches!(plain(&args[1]), Some("true" | "false")) {
                    return Err(refusal(
                        &args[1],
                        ScriptRefusal::InvalidOptionValue(key.into()),
                    ));
                }
                SourceCommandKind::Option
            }
            "declare-const" | "declare-fun" => {
                arity(
                    &form,
                    name,
                    args,
                    if name == "declare-const" { 2 } else { 3 },
                )?;
                self.semantic(&form, name)?;
                let symbol = identifier(&args[0], name)?;
                let result = if name == "declare-fun" {
                    let parameters = list(&args[1], name)?;
                    for parameter in parameters {
                        sort(parameter)?;
                    }
                    if !parameters.is_empty() {
                        return Err(ScriptFailure::Incomplete(
                            ScriptIncomplete::UnsupportedUfCombination,
                        ));
                    }
                    sort(&args[2])?
                } else {
                    sort(&args[1])?
                };
                self.bind(&args[0], &symbol)?;
                let index = self.declarations.len();
                self.declarations.push(ScriptDeclaration {
                    name: symbol,
                    sort: result,
                });
                SourceCommandKind::Declaration(index)
            }
            "define-fun" => {
                arity(&form, name, args, 4)?;
                self.semantic(&form, name)?;
                let symbol = identifier(&args[0], name)?;
                let parameter_forms = list(&args[1], name)?;
                let mut parameters = Vec::with_capacity(parameter_forms.len());
                let mut local = BTreeSet::new();
                for parameter in parameter_forms {
                    let pair = list(parameter, name)?;
                    arity(parameter, name, pair, 2)?;
                    let parameter_name = identifier(&pair[0], name)?;
                    if !local.insert(parameter_name.clone()) {
                        return Err(refusal(
                            &pair[0],
                            ScriptRefusal::DuplicateParameter(parameter_name),
                        ));
                    }
                    parameters.push((parameter_name, sort(&pair[1])?));
                }
                let result = sort(&args[2])?;
                self.bind(&args[0], &symbol)?;
                let index = self.definitions.len();
                self.definitions.push(ScriptDefinition {
                    name: symbol,
                    parameters,
                    result,
                    body: args[3].clone(),
                });
                SourceCommandKind::Definition(index)
            }
            "assert" => {
                arity(&form, name, args, 1)?;
                self.semantic(&form, name)?;
                let index = self.assertions.len();
                self.assertions.push(args[0].clone());
                SourceCommandKind::Assertion(index)
            }
            "check-sat" => {
                arity(&form, name, args, 0)?;
                if self.check_span.is_some() {
                    return Err(refusal(&form, ScriptRefusal::MultipleCheckSat));
                }
                self.semantic(&form, name)?;
                self.check_span = Some(form.span.clone());
                SourceCommandKind::CheckSat
            }
            "exit" => {
                arity(&form, name, args, 0)?;
                self.exited = true;
                SourceCommandKind::Exit
            }
            "get-model"
            | "get-assertions"
            | "get-proof"
            | "get-unsat-core"
            | "get-assignment"
            | "get-unsat-assumptions"
            | "get-value"
            | "get-info"
            | "get-option"
            | "echo" => {
                let expected = usize::from(matches!(
                    name,
                    "get-value" | "get-info" | "get-option" | "echo"
                ));
                arity(&form, name, args, expected)?;
                if self.check_span.is_none() {
                    return Err(refusal(
                        &form,
                        ScriptRefusal::ObservationBeforeCheck(name.into()),
                    ));
                }
                match name {
                    "get-value" => {
                        if list(&args[0], name)?.is_empty() {
                            return Err(refusal(
                                &args[0],
                                ScriptRefusal::MalformedArgument(name.into()),
                            ));
                        }
                    }
                    "get-info" | "get-option" => {
                        keyword(&args[0], name)?;
                    }
                    "echo" if !token(&args[0]).is_some_and(|t| t.kind == TokenKind::String) => {
                        return Err(refusal(
                            &args[0],
                            ScriptRefusal::MalformedArgument(name.into()),
                        ));
                    }
                    _ => {}
                }
                SourceCommandKind::Observation
            }
            "push" | "pop" => {
                return Err(refusal(
                    &form,
                    ScriptRefusal::IncrementalCommand(name.into()),
                ));
            }
            "reset" | "reset-assertions" => {
                return Err(refusal(&form, ScriptRefusal::ResetCommand(name.into())));
            }
            "check-sat-assuming" => {
                return Err(refusal(&form, ScriptRefusal::AssumptionsUnsupported));
            }
            "define-fun-rec" | "define-funs-rec" => {
                return Err(refusal(
                    &form,
                    ScriptRefusal::RecursionUnsupported(name.into()),
                ));
            }
            "declare-sort" => {
                arity(&form, name, args, 2)?;
                self.semantic(&form, name)?;
                identifier(&args[0], name)?;
                if !token(&args[1]).is_some_and(|t| t.kind == TokenKind::Numeral) {
                    return Err(refusal(
                        &args[1],
                        ScriptRefusal::MalformedArgument(name.into()),
                    ));
                }
                return Err(ScriptFailure::Incomplete(
                    ScriptIncomplete::UnsupportedUfCombination,
                ));
            }
            _ => {
                return Err(refusal(
                    head,
                    ScriptRefusal::UnsupportedCommand(name.into()),
                ));
            }
        };
        self.commands.push(SourceCommand { kind, form });
        Ok(())
    }
}

pub(super) fn check_script(
    bytes: &[u8],
    control: &CheckControl,
    node_budget: usize,
) -> Result<ScriptPlan, ScriptFailure> {
    control.poll().map_err(ScriptFailure::Stopped)?;
    let mut reader = SExprReader::new("script");
    reader.feed(bytes).map_err(ScriptFailure::Reader)?;
    reader.finish();
    let mut builder = PlanBuilder::default();
    let mut remaining = node_budget;
    loop {
        control.poll().map_err(ScriptFailure::Stopped)?;
        let form = match reader.next_form().map_err(ScriptFailure::Reader)? {
            ReadOutcome::Item(form) => form,
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => {
                return Err(ScriptFailure::Incomplete(ScriptIncomplete::ReaderNeedsMore));
            }
        };
        let mut pending = vec![&form];
        while let Some(node) = pending.pop() {
            control.poll().map_err(ScriptFailure::Stopped)?;
            if remaining == 0 {
                return Err(ScriptFailure::Incomplete(
                    ScriptIncomplete::CommandNodeBudget { limit: node_budget },
                ));
            }
            remaining -= 1;
            if let SExprKind::List(children) = &node.kind {
                pending.extend(children.iter());
            }
        }
        builder.command(form)?;
    }
    control.poll().map_err(ScriptFailure::Stopped)?;
    let logic = builder
        .logic
        .ok_or_else(|| absent(ScriptRefusal::MissingLogic))?;
    let check_span = builder
        .check_span
        .ok_or_else(|| absent(ScriptRefusal::MissingCheckSat))?;
    Ok(ScriptPlan {
        source: bytes.to_vec(),
        logic,
        commands: builder.commands,
        assertions: builder.assertions,
        declarations: builder.declarations,
        definitions: builder.definitions,
        declared_status: builder.declared_status,
        check_span,
    })
}

#[cfg(test)]
#[path = "script_tests.rs"]
mod tests;
