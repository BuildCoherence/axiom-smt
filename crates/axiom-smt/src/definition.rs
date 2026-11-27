use std::collections::{HashMap, HashSet};

use crate::reader::{SExpr, SExprKind, SourceSpan, Token, TokenKind};
use crate::session::{Session, SessionError};
use crate::term::{Arity, Declaration, Operator, QuantifiedOperator, Sort};

/// An identity for one session-owned function definition.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DefinitionId {
    pub(crate) session: u64,
    pub(crate) index: u64,
}

/// A typed formal parameter of a function definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefinitionParameter {
    pub name: String,
    pub source: SourceSpan,
    pub sort: Sort,
}

/// One typed node in a function body's symbolic template.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemplateNode {
    pub source: SourceSpan,
    pub sort: Sort,
    pub operator: TemplateOperator,
    pub arguments: Vec<usize>,
}

/// A template node's meaning before ground arguments exist.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TemplateOperator {
    Parameter(usize),
    Binding(usize),
    Alias,
    Core(Operator),
    Declaration(Declaration),
    Definition(DefinitionId),
    Quantified(QuantifiedOperator),
    Shift(u32),
}

/// A simultaneous `let` binder retained for later source reconstruction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemplateBinding {
    pub name: String,
    pub name_source: SourceSpan,
    pub value_source: SourceSpan,
    pub scope_source: SourceSpan,
    pub value: usize,
}

/// An immutable, located symbolic body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefinitionTemplate {
    pub nodes: Vec<TemplateNode>,
    pub bindings: Vec<TemplateBinding>,
    pub root: usize,
}

/// A registered SMT-LIB function definition and its original form.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Definition {
    pub id: DefinitionId,
    pub name: String,
    pub name_source: SourceSpan,
    pub original: SExpr,
    pub parameters: Vec<DefinitionParameter>,
    pub result: Sort,
    pub template: DefinitionTemplate,
}

pub(crate) struct PreparedDefinition {
    pub(crate) owner: u64,
    pub(crate) generation: u64,
    pub(crate) name: String,
    pub(crate) name_source: SourceSpan,
    pub(crate) original: SExpr,
    pub(crate) parameters: Vec<DefinitionParameter>,
    pub(crate) result: Sort,
    pub(crate) template: DefinitionTemplate,
}

impl PreparedDefinition {
    pub(crate) fn into_definition(self, id: DefinitionId) -> Definition {
        Definition {
            id,
            name: self.name,
            name_source: self.name_source,
            original: self.original,
            parameters: self.parameters,
            result: self.result,
            template: self.template,
        }
    }
}

/// A located definition-registration failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefinitionError {
    pub span: SourceSpan,
    pub kind: DefinitionErrorKind,
}

/// Why a definition could not enter the current signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DefinitionErrorKind {
    MalformedCommand,
    MalformedParameter,
    DuplicateParameter(String),
    InvalidName(String),
    CoreSymbolBinder(String),
    BoundSymbolApplication(String),
    UnknownSymbol(String),
    UnknownSort(String),
    RecursiveDefinition(String),
    UnsupportedCommand(String),
    UnsupportedTerm(String),
    Arity { expected: Arity, actual: usize },
    SortMismatch { expected: Sort, actual: Sort },
    Session(SessionError),
    DepthExceeded { limit: usize },
}

#[derive(Clone, Copy)]
enum LocalValue {
    Parameter(usize, Sort),
    Binding(usize, usize, Sort, u32),
    Quantified(u32, Sort),
}

struct Builder<'a> {
    session: &'a mut Session,
    name: &'a str,
    arrays: bool,
    nodes: Vec<TemplateNode>,
    bindings: Vec<TemplateBinding>,
    environment: HashMap<String, Vec<LocalValue>>,
    quantified_depth: u32,
}

enum LowerFrame<'a> {
    Visit(&'a SExpr),
    Apply {
        form: &'a SExpr,
        token: &'a Token,
        bit_vector: Option<crate::term::BitVectorOperator>,
        arguments: usize,
    },
    BindLetValue {
        form: &'a SExpr,
        entries: Vec<(&'a Token, &'a SExpr)>,
        next: usize,
        additions: Vec<(String, LocalValue)>,
        body: &'a SExpr,
    },
    FinishLet {
        form: &'a SExpr,
        names: Vec<String>,
    },
    FinishQuantifier {
        form: &'a SExpr,
        parameters: Vec<DefinitionParameter>,
        forall: bool,
    },
    FinishAnnotation {
        form: &'a SExpr,
        sizes: Vec<usize>,
    },
}

impl Builder<'_> {
    fn push_node(
        &mut self,
        source: &SourceSpan,
        sort: Sort,
        operator: TemplateOperator,
        arguments: Vec<usize>,
    ) -> usize {
        let index = self.nodes.len();
        self.nodes.push(TemplateNode {
            source: source.clone(),
            sort,
            operator,
            arguments,
        });
        index
    }

    fn local(&self, name: &str) -> Option<LocalValue> {
        self.environment
            .get(name)
            .and_then(|stack| stack.last().copied())
    }

    fn push_local(&mut self, name: String, value: LocalValue) {
        self.environment.entry(name).or_default().push(value);
    }

    fn pop_local(&mut self, name: &str) {
        let stack = self
            .environment
            .get_mut(name)
            .expect("active definition binder");
        stack.pop();
        if stack.is_empty() {
            self.environment.remove(name);
        }
    }

    fn lower(&mut self, form: &SExpr) -> Result<usize, DefinitionError> {
        let mut pending = vec![LowerFrame::Visit(form)];
        let mut completed = Vec::new();
        let result = (|| {
            while let Some(frame) = pending.pop() {
                match frame {
                    LowerFrame::Visit(form) => {
                        if let Some(literal) = self.bit_vector_literal(form)? {
                            completed.push(literal);
                            continue;
                        }
                        match &form.kind {
                            SExprKind::Atom(token)
                                if matches!(
                                    token.kind,
                                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                                ) =>
                            {
                                completed.push(self.symbol(form, token)?);
                            }
                            SExprKind::Atom(token) => {
                                return Err(error(
                                    &token.span,
                                    DefinitionErrorKind::UnsupportedTerm(token.text.clone()),
                                ));
                            }
                            SExprKind::List(items) => {
                                let Some(head) = items.first() else {
                                    return Err(error(
                                        &form.span,
                                        DefinitionErrorKind::MalformedCommand,
                                    ));
                                };
                                let SExprKind::Atom(token) = &head.kind else {
                                    if self.session.config().logic.is_quantified_bit_vector() {
                                        let operator = bv_quantified::indexed(head)?;
                                        pending.push(LowerFrame::Apply {
                                            form,
                                            token: bv_quantified::head_token(head),
                                            bit_vector: Some(operator),
                                            arguments: items.len() - 1,
                                        });
                                        pending
                                            .extend(items[1..].iter().rev().map(LowerFrame::Visit));
                                        continue;
                                    }
                                    return Err(error(
                                        &head.span,
                                        DefinitionErrorKind::UnsupportedTerm(String::from(
                                            "qualified head",
                                        )),
                                    ));
                                };
                                if token.kind == TokenKind::Reserved && token.text == "let" {
                                    let entries = self.parse_let(form, items)?;
                                    let first_value = entries[0].1;
                                    pending.push(LowerFrame::BindLetValue {
                                        form,
                                        entries,
                                        next: 0,
                                        additions: Vec::new(),
                                        body: &items[2],
                                    });
                                    pending.push(LowerFrame::Visit(first_value));
                                    continue;
                                }
                                if token.kind == TokenKind::Reserved
                                    && self.session.config().logic.has_quantifiers()
                                {
                                    match token.text.as_str() {
                                        "forall" | "exists" => {
                                            if items.len() != 3 {
                                                return Err(error(
                                                    &form.span,
                                                    DefinitionErrorKind::MalformedCommand,
                                                ));
                                            }
                                            let parameters =
                                                parse_parameters(self.session, &items[1])?;
                                            if parameters.is_empty() {
                                                return Err(error(
                                                    &items[1].span,
                                                    DefinitionErrorKind::MalformedParameter,
                                                ));
                                            }
                                            for parameter in &parameters {
                                                self.quantified_depth += 1;
                                                self.push_local(
                                                    parameter.name.clone(),
                                                    LocalValue::Quantified(
                                                        self.quantified_depth,
                                                        parameter.sort,
                                                    ),
                                                );
                                            }
                                            pending.push(LowerFrame::FinishQuantifier {
                                                form,
                                                parameters,
                                                forall: token.text == "forall",
                                            });
                                            pending.push(LowerFrame::Visit(&items[2]));
                                            continue;
                                        }
                                        "!" => {
                                            let (operands, sizes) =
                                                quantified::annotation(form, items)?;
                                            pending
                                                .push(LowerFrame::FinishAnnotation { form, sizes });
                                            pending.extend(
                                                operands.into_iter().rev().map(LowerFrame::Visit),
                                            );
                                            continue;
                                        }
                                        _ => {}
                                    }
                                }
                                if !matches!(
                                    token.kind,
                                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                                ) {
                                    return Err(error(
                                        &token.span,
                                        DefinitionErrorKind::UnsupportedTerm(token.text.clone()),
                                    ));
                                }
                                if self.local(&token.text).is_some() {
                                    return Err(error(
                                        &token.span,
                                        DefinitionErrorKind::BoundSymbolApplication(
                                            token.text.clone(),
                                        ),
                                    ));
                                }
                                if items.len() == 1 {
                                    return Err(error(
                                        &form.span,
                                        DefinitionErrorKind::Arity {
                                            expected: core_arity(&token.text)
                                                .unwrap_or(Arity::AtLeast(1)),
                                            actual: 0,
                                        },
                                    ));
                                }
                                pending.push(LowerFrame::Apply {
                                    form,
                                    token,
                                    bit_vector: None,
                                    arguments: items.len() - 1,
                                });
                                pending.extend(items[1..].iter().rev().map(LowerFrame::Visit));
                            }
                        }
                    }
                    LowerFrame::Apply {
                        form,
                        token,
                        bit_vector,
                        arguments,
                    } => {
                        let values = completed.split_off(completed.len() - arguments);
                        completed.push(if let Some(operator) = bit_vector {
                            self.bit_vector_application(form, operator, values)?
                        } else {
                            self.application(form, token, values)?
                        });
                    }
                    LowerFrame::BindLetValue {
                        form,
                        entries,
                        next,
                        mut additions,
                        body,
                    } => {
                        let value = completed.pop().expect("completed let value");
                        let (name, value_form) = entries[next];
                        let sort = self.nodes[value].sort;
                        let binding = self.bindings.len();
                        self.bindings.push(TemplateBinding {
                            name: name.text.clone(),
                            name_source: name.span.clone(),
                            value_source: value_form.span.clone(),
                            scope_source: form.span.clone(),
                            value,
                        });
                        additions.push((
                            name.text.clone(),
                            LocalValue::Binding(binding, value, sort, self.quantified_depth),
                        ));
                        if next + 1 < entries.len() {
                            let next_value = entries[next + 1].1;
                            pending.push(LowerFrame::BindLetValue {
                                form,
                                entries,
                                next: next + 1,
                                additions,
                                body,
                            });
                            pending.push(LowerFrame::Visit(next_value));
                            continue;
                        }
                        for (name, value) in &additions {
                            self.push_local(name.clone(), *value);
                        }
                        pending.push(LowerFrame::FinishLet {
                            form,
                            names: additions.into_iter().map(|(name, _)| name).collect(),
                        });
                        pending.push(LowerFrame::Visit(body));
                    }
                    LowerFrame::FinishLet { form, names } => {
                        let body = completed.pop().expect("completed let body");
                        for name in names.iter().rev() {
                            self.pop_local(name);
                        }
                        let sort = self.nodes[body].sort;
                        completed.push(self.push_node(
                            &form.span,
                            sort,
                            TemplateOperator::Alias,
                            vec![body],
                        ));
                    }
                    LowerFrame::FinishQuantifier {
                        form,
                        parameters,
                        forall,
                    } => {
                        let mut body = completed.pop().expect("completed quantifier body");
                        for parameter in parameters.iter().rev() {
                            self.pop_local(&parameter.name);
                            self.quantified_depth -= 1;
                        }
                        check_sort(&form.span, self.session.bool_sort(), self.nodes[body].sort)?;
                        for parameter in parameters.iter().rev() {
                            let operator = if forall {
                                QuantifiedOperator::Forall(parameter.sort)
                            } else {
                                QuantifiedOperator::Exists(parameter.sort)
                            };
                            body = self.push_node(
                                &form.span,
                                self.session.bool_sort(),
                                TemplateOperator::Quantified(operator),
                                vec![body],
                            );
                        }
                        completed.push(body);
                    }
                    LowerFrame::FinishAnnotation { form, sizes } => {
                        let count = 1 + sizes.iter().sum::<usize>();
                        let operands = completed.split_off(completed.len() - count);
                        let mut body = operands[0];
                        let mut next = 1;
                        for size in sizes {
                            check_sort(
                                &form.span,
                                self.session.bool_sort(),
                                self.nodes[body].sort,
                            )?;
                            let mut arguments = vec![body];
                            arguments.extend_from_slice(&operands[next..next + size]);
                            next += size;
                            body = self.push_node(
                                &form.span,
                                self.session.bool_sort(),
                                TemplateOperator::Quantified(QuantifiedOperator::Pattern),
                                arguments,
                            );
                        }
                        completed.push(body);
                    }
                }
            }
            Ok(completed.pop().expect("completed definition body"))
        })();
        if result.is_err() {
            for frame in pending.iter().rev() {
                match frame {
                    LowerFrame::FinishLet { names, .. } => {
                        for name in names.iter().rev() {
                            self.pop_local(name);
                        }
                    }
                    LowerFrame::FinishQuantifier { parameters, .. } => {
                        for parameter in parameters.iter().rev() {
                            self.pop_local(&parameter.name);
                            self.quantified_depth -= 1;
                        }
                    }
                    _ => {}
                }
            }
        }
        result
    }

    fn symbol(&mut self, form: &SExpr, token: &Token) -> Result<usize, DefinitionError> {
        if (token.text == "true" || token.text == "false") && self.local(&token.text).is_none() {
            return Ok(self.push_node(
                &form.span,
                self.session.bool_sort(),
                TemplateOperator::Core(Operator::BoolConst(token.text == "true")),
                Vec::new(),
            ));
        }
        if let Some(expected) =
            core_arity(&token.text).filter(|_| self.local(&token.text).is_none())
        {
            return Err(error(
                &form.span,
                DefinitionErrorKind::Arity {
                    expected,
                    actual: 0,
                },
            ));
        }
        if let Some(value) = self.local(&token.text) {
            let (sort, operator, arguments, depth) = match value {
                LocalValue::Parameter(index, sort) => {
                    (sort, TemplateOperator::Parameter(index), Vec::new(), 0)
                }
                LocalValue::Binding(binding, value, sort, depth) => {
                    (sort, TemplateOperator::Binding(binding), vec![value], depth)
                }
                LocalValue::Quantified(depth, sort) => {
                    return Ok(self.push_node(
                        &form.span,
                        sort,
                        TemplateOperator::Quantified(QuantifiedOperator::Bound {
                            index: self.quantified_depth - depth,
                            sort,
                        }),
                        Vec::new(),
                    ))
                }
            };
            let value = self.push_node(&form.span, sort, operator, arguments);
            return Ok(if self.quantified_depth > depth {
                self.push_node(
                    &form.span,
                    sort,
                    TemplateOperator::Shift(self.quantified_depth - depth),
                    vec![value],
                )
            } else {
                value
            });
        }
        self.application(form, token, Vec::new())
    }

    fn parse_let<'a>(
        &self,
        form: &SExpr,
        items: &'a [SExpr],
    ) -> Result<Vec<(&'a Token, &'a SExpr)>, DefinitionError> {
        if items.len() != 3 {
            return Err(error(&form.span, DefinitionErrorKind::MalformedCommand));
        }
        let SExprKind::List(entries) = &items[1].kind else {
            return Err(error(&items[1].span, DefinitionErrorKind::MalformedCommand));
        };
        if entries.is_empty() {
            return Err(error(&items[1].span, DefinitionErrorKind::MalformedCommand));
        }
        let mut seen = HashSet::new();
        let mut parsed = Vec::with_capacity(entries.len());
        for entry in entries {
            let SExprKind::List(pair) = &entry.kind else {
                return Err(error(&entry.span, DefinitionErrorKind::MalformedCommand));
            };
            if pair.len() != 2 {
                return Err(error(&entry.span, DefinitionErrorKind::MalformedCommand));
            }
            let SExprKind::Atom(name) = &pair[0].kind else {
                return Err(error(&pair[0].span, DefinitionErrorKind::MalformedCommand));
            };
            if !matches!(name.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
                return Err(error(&name.span, DefinitionErrorKind::MalformedCommand));
            }
            if !seen.insert(name.text.as_str()) {
                return Err(error(
                    &name.span,
                    DefinitionErrorKind::DuplicateParameter(name.text.clone()),
                ));
            }
            parsed.push((name, &pair[1]));
        }
        Ok(parsed)
    }

    fn application(
        &mut self,
        form: &SExpr,
        token: &Token,
        arguments: Vec<usize>,
    ) -> Result<usize, DefinitionError> {
        if self.session.config().logic.is_quantified_bit_vector()
            && matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            )
        {
            if let Some(operator) = crate::term::BitVectorOperator::parse(&token.text) {
                return self.bit_vector_application(form, operator, arguments);
            }
        }
        let sorts: Vec<_> = arguments
            .iter()
            .map(|&index| self.nodes[index].sort)
            .collect();
        if let Some((operator, result)) = self.core_operator(&token.text, &sorts, &form.span)? {
            return Ok(self.push_node(
                &form.span,
                result,
                TemplateOperator::Core(operator),
                arguments,
            ));
        }
        let symbol = if self.arrays && matches!(token.text.as_str(), "select" | "store") {
            let expected = if token.text == "select" { 2 } else { 3 };
            check_arity(&form.span, Arity::Exact(expected), sorts.len())?;
            let declaration = self
                .session
                .array_operator(&token.text, sorts[0])
                .ok_or_else(|| {
                    error(
                        &token.span,
                        DefinitionErrorKind::UnsupportedTerm(token.text.clone()),
                    )
                })?;
            Some(FunctionSymbol::Declaration(declaration))
        } else {
            self.session.function_symbol(&token.text)
        };
        let Some(symbol) = symbol else {
            let kind = if token.text == self.name {
                DefinitionErrorKind::RecursiveDefinition(token.text.clone())
            } else {
                DefinitionErrorKind::UnknownSymbol(token.text.clone())
            };
            return Err(error(&token.span, kind));
        };
        let (expected, result, operator) =
            match symbol {
                FunctionSymbol::Declaration(declaration) => {
                    let view = self.session.declaration(declaration).map_err(|failure| {
                        error(&token.span, DefinitionErrorKind::Session(failure))
                    })?;
                    (
                        view.arguments.to_vec(),
                        view.result,
                        TemplateOperator::Declaration(declaration),
                    )
                }
                FunctionSymbol::Definition(definition) => {
                    let view = self.session.definition(definition).map_err(|failure| {
                        error(&token.span, DefinitionErrorKind::Session(failure))
                    })?;
                    (
                        view.parameters.iter().map(|p| p.sort).collect(),
                        view.result,
                        TemplateOperator::Definition(definition),
                    )
                }
            };
        check_arity(&form.span, Arity::Exact(expected.len()), sorts.len())?;
        for (expected, actual) in expected.into_iter().zip(sorts) {
            check_sort(&form.span, expected, actual)?;
        }
        Ok(self.push_node(&form.span, result, operator, arguments))
    }

    fn core_operator(
        &self,
        name: &str,
        sorts: &[Sort],
        source: &SourceSpan,
    ) -> Result<Option<(Operator, Sort)>, DefinitionError> {
        let Some(arity) = core_arity(name) else {
            return Ok(None);
        };
        check_arity(source, arity, sorts.len())?;
        let boolean = self.session.bool_sort();
        let (operator, result) = match name {
            "true" | "false" => (Operator::BoolConst(name == "true"), boolean),
            "not" | "and" | "or" | "=>" | "xor" => {
                for &actual in sorts {
                    check_sort(source, boolean, actual)?;
                }
                let operator = match name {
                    "not" => Operator::Not,
                    "and" => Operator::And,
                    "or" => Operator::Or,
                    "=>" => Operator::Implies,
                    "xor" => Operator::Xor,
                    _ => unreachable!(),
                };
                (operator, boolean)
            }
            "=" | "distinct" => {
                for &actual in &sorts[1..] {
                    check_sort(source, sorts[0], actual)?;
                }
                (
                    if name == "=" {
                        Operator::Equal
                    } else {
                        Operator::Distinct
                    },
                    boolean,
                )
            }
            "ite" => {
                check_sort(source, boolean, sorts[0])?;
                check_sort(source, sorts[1], sorts[2])?;
                (Operator::Ite, sorts[1])
            }
            _ => unreachable!(),
        };
        Ok(Some((operator, result)))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FunctionSymbol {
    Declaration(Declaration),
    Definition(DefinitionId),
}

pub(crate) fn is_core_name(name: &str) -> bool {
    core_arity(name).is_some()
}

pub(crate) fn core_arity(name: &str) -> Option<Arity> {
    match name {
        "true" | "false" => Some(Arity::Exact(0)),
        "not" => Some(Arity::Exact(1)),
        "ite" => Some(Arity::Exact(3)),
        "and" | "or" | "=>" | "xor" | "=" | "distinct" => Some(Arity::AtLeast(2)),
        _ => None,
    }
}

fn check_arity(source: &SourceSpan, expected: Arity, actual: usize) -> Result<(), DefinitionError> {
    if expected.admits(actual) {
        Ok(())
    } else {
        Err(error(
            source,
            DefinitionErrorKind::Arity { expected, actual },
        ))
    }
}

fn check_sort(source: &SourceSpan, expected: Sort, actual: Sort) -> Result<(), DefinitionError> {
    if expected == actual {
        Ok(())
    } else {
        Err(error(
            source,
            DefinitionErrorKind::SortMismatch { expected, actual },
        ))
    }
}

fn error(span: &SourceSpan, kind: DefinitionErrorKind) -> DefinitionError {
    DefinitionError {
        span: span.clone(),
        kind,
    }
}

fn parse_sort(session: &mut Session, form: &SExpr) -> Result<Sort, DefinitionError> {
    if session.config().logic.is_quantified_bit_vector() {
        let syntax = crate::reader::Syntax::from_tree(form);
        let sort = crate::elaboration::bv_syntax::public::parse_sort(session, syntax.root())
            .map_err(|failure| {
                error(
                    &form.span,
                    DefinitionErrorKind::UnsupportedTerm(format!("{failure:?}")),
                )
            })?;
        return crate::elaboration::bv_syntax::public::intern_sort(session, sort)
            .map_err(|failure| error(&form.span, DefinitionErrorKind::Session(failure)));
    }
    let SExprKind::Atom(token) = &form.kind else {
        return Err(error(
            &form.span,
            DefinitionErrorKind::UnsupportedTerm(String::from("sort application")),
        ));
    };
    if !matches!(
        token.kind,
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
    ) {
        return Err(error(&token.span, DefinitionErrorKind::MalformedParameter));
    }
    session
        .lookup_sort(&token.text)
        .map_err(|session_error| match session_error {
            SessionError::UnknownSort(_) => error(
                &token.span,
                DefinitionErrorKind::UnknownSort(token.text.clone()),
            ),
            other => error(&token.span, DefinitionErrorKind::Session(other)),
        })
}

fn parse_parameters(
    session: &mut Session,
    form: &SExpr,
) -> Result<Vec<DefinitionParameter>, DefinitionError> {
    let SExprKind::List(entries) = &form.kind else {
        return Err(error(&form.span, DefinitionErrorKind::MalformedCommand));
    };
    let mut seen = HashSet::new();
    let mut parameters = Vec::with_capacity(entries.len());
    for entry in entries {
        let SExprKind::List(pair) = &entry.kind else {
            return Err(error(&entry.span, DefinitionErrorKind::MalformedParameter));
        };
        if pair.len() != 2 {
            return Err(error(&entry.span, DefinitionErrorKind::MalformedParameter));
        }
        let SExprKind::Atom(name) = &pair[0].kind else {
            return Err(error(
                &pair[0].span,
                DefinitionErrorKind::MalformedParameter,
            ));
        };
        if !matches!(name.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
            return Err(error(&name.span, DefinitionErrorKind::MalformedParameter));
        }
        if !seen.insert(name.text.as_str()) {
            return Err(error(
                &name.span,
                DefinitionErrorKind::DuplicateParameter(name.text.clone()),
            ));
        }
        parameters.push(DefinitionParameter {
            name: name.text.clone(),
            source: name.span.clone(),
            sort: parse_sort(session, &pair[1])?,
        });
    }
    Ok(parameters)
}

pub(crate) fn prepare_definition(
    session: &mut Session,
    original: SExpr,
) -> Result<PreparedDefinition, DefinitionError> {
    let SExprKind::List(items) = &original.kind else {
        return Err(error(&original.span, DefinitionErrorKind::MalformedCommand));
    };
    let Some(SExpr {
        kind: SExprKind::Atom(head),
        ..
    }) = items.first()
    else {
        return Err(error(&original.span, DefinitionErrorKind::MalformedCommand));
    };
    if head.kind != TokenKind::Reserved || head.text != "define-fun" {
        let kind = if matches!(
            head.text.as_str(),
            "define-fun-rec" | "define-funs-rec" | "define-const"
        ) {
            DefinitionErrorKind::UnsupportedCommand(head.text.clone())
        } else {
            DefinitionErrorKind::MalformedCommand
        };
        return Err(error(&head.span, kind));
    }
    if items.len() != 5 {
        return Err(error(&original.span, DefinitionErrorKind::MalformedCommand));
    }
    let SExprKind::Atom(name) = &items[1].kind else {
        return Err(error(&items[1].span, DefinitionErrorKind::MalformedCommand));
    };
    if !matches!(name.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
        return Err(error(&name.span, DefinitionErrorKind::MalformedCommand));
    }
    if name.text.starts_with('.') {
        return Err(error(
            &name.span,
            DefinitionErrorKind::InvalidName(name.text.clone()),
        ));
    }
    if is_core_name(&name.text) || session.function_symbol(&name.text).is_some() {
        return Err(error(
            &name.span,
            DefinitionErrorKind::Session(SessionError::DuplicateDeclaration(name.text.clone())),
        ));
    }
    let parameters = parse_parameters(session, &items[2])?;
    let result = parse_sort(session, &items[3])?;
    let arrays =
        session.config().logic == crate::query::Logic::QfAx || session.config().logic.has_arrays();
    let mut builder = Builder {
        session,
        name: &name.text,
        arrays,
        nodes: Vec::new(),
        bindings: Vec::new(),
        environment: HashMap::new(),
        quantified_depth: 0,
    };
    for (index, parameter) in parameters.iter().enumerate() {
        builder.push_local(
            parameter.name.clone(),
            LocalValue::Parameter(index, parameter.sort),
        );
    }
    let root = builder.lower(&items[4])?;
    check_sort(&items[4].span, result, builder.nodes[root].sort)?;
    let template = DefinitionTemplate {
        nodes: builder.nodes,
        bindings: builder.bindings,
        root,
    };
    Ok(PreparedDefinition {
        owner: session.identity(),
        generation: session.query_generation(),
        name: name.text.clone(),
        name_source: name.span.clone(),
        original,
        parameters,
        result,
        template,
    })
}

#[allow(
    dead_code,
    reason = "Array syntax elaboration has only an internal test entry."
)]
pub(crate) fn validate_array_term(
    session: &mut Session,
    original: &SExpr,
) -> Result<(), DefinitionError> {
    let mut builder = Builder {
        session,
        name: "",
        arrays: true,
        nodes: Vec::new(),
        bindings: Vec::new(),
        environment: HashMap::new(),
        quantified_depth: 0,
    };
    builder.lower(original).map(|_| ())
}

/// Validates and registers one nonrecursive SMT-LIB `define-fun` command.
pub fn define_fun(session: &mut Session, original: SExpr) -> Result<DefinitionId, DefinitionError> {
    if session.config().logic.is_bit_vector() {
        return session.with_command_terms(|session| {
            if session.config().logic.is_quantified_bit_vector() {
                define_typed(session, original)
            } else {
                bit_vector::define(session, original)
            }
        });
    }
    define_typed(session, original)
}

pub(crate) fn define_fun_node(
    session: &mut Session,
    original: crate::reader::Node<'_>,
) -> Result<DefinitionId, DefinitionError> {
    if session.config().logic.is_bit_vector() && !session.config().logic.is_quantified_bit_vector()
    {
        return session.with_command_terms(|session| bit_vector::define_node(session, original));
    }
    define_fun(session, original.to_sexpr())
}

fn define_typed(session: &mut Session, original: SExpr) -> Result<DefinitionId, DefinitionError> {
    let prepared = prepare_definition(session, original)?;
    let source = prepared.name_source.clone();
    session
        .register_definition(prepared)
        .map_err(|failure| error(&source, DefinitionErrorKind::Session(failure)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elaboration::{elaborate, ElaborateErrorKind, MAX_EXPANDED_NODES};
    use crate::reader::{ReadOutcome, SExprReader};

    fn form(source: &str) -> SExpr {
        let mut reader = SExprReader::new("prepared.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            other => panic!("expected a form, got {other:?}"),
        }
    }

    #[test]
    fn quantified_templates_match_direct_terms_without_variable_capture() {
        let mut session = Session::try_with_config(crate::query::SessionConfig {
            logic: crate::query::Logic::Uf,
            ..Default::default()
        })
        .unwrap();
        let sort = session.declare_sort("U").unwrap();
        session.declare("a", &[], sort).unwrap();
        session.declare("P", &[sort], session.bool_sort()).unwrap();
        for source in [
            "(define-fun f ((x U)) Bool (forall ((y U)) (= x y)))",
            "(define-fun b ((p Bool)) Bool (forall ((x U)) p))",
            "(define-fun l ((x U)) Bool (forall ((y U)) (let ((z y) (v x)) (exists ((w U)) (= z v)))))",
            "(define-fun q () Bool (exists ((y U)) (f y)))",
            "(define-fun s ((x U)) Bool (forall ((x U) (y U)) (exists ((x U)) (= x y))))",
            "(define-fun t ((x U)) Bool (forall ((y U)) (! (= x y) :qid t :pattern ((P x) (P y)) :pattern ((P y)))))",
            "(define-fun m ((x U)) Bool (let ((y x)) (forall ((x U)) (let ((x y) (y x)) (= x y)))))",
            "(define-fun n () Bool (forall ((x U)) (! (= x x) :qid n :no-pattern (P x))))",
            "(define-fun v () Bool (forall ((x U)) (! (= x x) :qid :skolemid)))",
        ] {
            define_fun(&mut session, form(source)).unwrap();
        }
        for (call, direct) in [
            ("q", "(exists ((y U)) (forall ((z U)) (= y z)))"),
            (
                "(forall ((y U)) (f y))",
                "(forall ((y U)) (forall ((z U)) (= y z)))",
            ),
            ("(l a)", "(forall ((y U)) (exists ((w U)) (= y a)))"),
            ("(s a)", "(forall ((x U) (y U)) (exists ((x U)) (= x y)))"),
            (
                "(exists ((y U)) (b (forall ((z U)) (= y z))))",
                "(exists ((y U)) (forall ((x U)) (forall ((z U)) (= y z))))",
            ),
            (
                "(t a)",
                "(forall ((y U)) (! (= a y) :qid t :pattern ((P a) (P y)) :pattern ((P y))))",
            ),
            ("(m a)", "(forall ((x U)) (= a x))"),
            ("n", "(forall ((x U)) (! (= x x) :qid n :no-pattern (P x)))"),
            ("v", "(forall ((x U)) (! (= x x) :qid :skolemid))"),
        ] {
            let expanded = elaborate(&mut session, form(call)).unwrap();
            let direct = elaborate(&mut session, form(direct)).unwrap();
            assert_eq!(expanded.term, direct.term, "{call}");
        }
    }

    #[test]
    fn quantified_definitions_are_refused_by_the_bit_vector_environment() {
        for source in [
            "(define-fun q () Bool (forall ((b Bool)) b))",
            "(define-fun f ((p Bool)) Bool (forall ((b Bool)) p))",
        ] {
            let mut session = Session::try_with_config(crate::query::SessionConfig {
                logic: crate::query::Logic::Uf,
                ..Default::default()
            })
            .unwrap();
            define_fun(&mut session, form(source)).unwrap();
            assert!(matches!(
                session.bit_vector_environment(),
                Err(SessionError::QuantifierOutsideLogic(
                    crate::query::Logic::Uf
                ))
            ));
        }
    }

    #[test]
    fn quantified_definition_readback_refuses_value_and_preserves_model() {
        let mut session = Session::try_with_config(crate::query::SessionConfig {
            logic: crate::query::Logic::Uf,
            ..Default::default()
        })
        .unwrap();
        define_fun(
            &mut session,
            form("(define-fun q () Bool (forall ((b Bool)) (= b b)))"),
        )
        .unwrap();
        define_fun(
            &mut session,
            form("(define-fun f ((p Bool)) Bool (forall ((b Bool)) p))"),
        )
        .unwrap();
        assert_eq!(
            session.check(&[], crate::query::CheckLimits::default()),
            Ok(crate::session::CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let before = session.serialize_model(handle).unwrap();
        assert_eq!(
            session.get_value_readback(handle, &form("q")),
            Err(crate::session::ModelAccessError::InvalidValueTerm)
        );
        assert_eq!(
            session.get_value_readback(handle, &form("(f true)")),
            Err(crate::session::ModelAccessError::InvalidValueTerm)
        );
        assert_eq!(session.current_model_handle(), Some(handle));
        assert_eq!(session.serialize_model(handle).unwrap(), before);
    }

    #[test]
    fn prepared_definition_cannot_commit_after_sort_retirement() {
        let mut session = Session::new();
        session.push(1).unwrap();
        session.declare_sort("S").unwrap();
        let prepared =
            prepare_definition(&mut session, form("(define-fun c ((x S)) S x)")).unwrap();
        session.pop(1).unwrap();
        let before = session.stats();
        let generation = session.query_generation();
        assert_eq!(
            session.register_definition(prepared),
            Err(SessionError::StaleDefinitionPreparation)
        );
        assert_eq!(session.stats(), before);
        assert_eq!(session.query_generation(), generation);
        assert_eq!(
            session.lookup_definition("c"),
            Err(SessionError::UnknownDefinition)
        );
    }

    #[test]
    fn prepared_definition_cannot_cross_sessions() {
        let mut first = Session::new();
        let prepared = prepare_definition(&mut first, form("(define-fun c () Bool true)")).unwrap();
        let mut second = Session::new();
        assert_eq!(
            second.register_definition(prepared),
            Err(SessionError::StaleDefinitionPreparation)
        );
        assert_eq!(second.stats().active_definitions, 0);
    }

    #[test]
    fn nested_let_rhs_keeps_source_order_and_parallel_scope() {
        let mut session = Session::new();
        let id = define_fun(
            &mut session,
            form("(define-fun f () Bool (let ((a true) (b (let ((c false)) c))) b))"),
        )
        .unwrap();
        let definition = session.definition(id).unwrap();
        let names = definition
            .template
            .bindings
            .iter()
            .map(|binding| binding.name.as_str())
            .collect::<Vec<_>>();
        assert_eq!(names, ["a", "c", "b"]);
        let expanded = elaborate(&mut session, form("f")).unwrap();
        let direct = elaborate(&mut session, form("false")).unwrap();
        assert_eq!(expanded.term, direct.term);
    }

    #[test]
    fn deep_template_shadowing_expansion_and_failure_are_stack_safe() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let depth = 5_000;
                let prefix = "(let ((x x)) ".repeat(depth);
                let suffix = ")".repeat(depth);
                let body = format!("{prefix}(= x x){suffix}");
                let source = format!("(define-fun deep ((x S)) Bool {body})");
                let mut session = Session::new();
                let sort = session.declare_sort("S").unwrap();
                session.declare("a", &[], sort).unwrap();
                let id = define_fun(&mut session, form(&source)).unwrap();
                let nodes_per_call = session.definition(id).unwrap().template.nodes.len();
                assert_eq!(session.definition(id).unwrap().template.bindings.len(), depth);
                let expanded = elaborate(&mut session, form("(deep a)")).unwrap();
                let direct = elaborate(&mut session, form("(= a a)")).unwrap();
                assert_eq!(expanded.term, direct.term);
                assert_eq!(expanded.expansions[0].definition.template.bindings.len(), depth);

                let calls = std::iter::repeat_n(
                    "(deep a)",
                    MAX_EXPANDED_NODES / nodes_per_call + 1,
                )
                .collect::<Vec<_>>()
                .join(" ");
                let over_budget = format!("(and {calls})");
                let before = session.stats();
                let failure = match elaborate(&mut session, form(&over_budget)) {
                    Ok(_) => panic!("expansion exceeded its node budget"),
                    Err(error) => error,
                };
                assert!(matches!(failure.kind, ElaborateErrorKind::ExpansionNodeLimitExceeded { .. }));
                assert_eq!(session.stats(), before);

                let malformed = form(&format!("{prefix}missing{suffix}"));
                let mut builder = Builder {
                    session: &mut session,
                    name: "malformed",
                    arrays: false,
                    nodes: Vec::new(),
                    bindings: Vec::new(),
                    environment: HashMap::new(),
                    quantified_depth: 0,
                };
                builder.push_local(String::from("x"), LocalValue::Parameter(0, sort));
                let failure = builder.lower(&malformed).unwrap_err();
                assert_eq!(failure.kind, DefinitionErrorKind::UnknownSymbol(String::from("missing")));
                assert_eq!(failure.span.start, prefix.len());
                assert!(matches!(builder.local("x"), Some(LocalValue::Parameter(0, value)) if value == sort));
                assert_eq!(session.stats(), before);

                let application = form(&format!(
                    "{}x{}",
                    "(not ".repeat(depth),
                    ")".repeat(depth)
                ));
                let mut builder = Builder {
                    session: &mut session,
                    name: "application",
                    arrays: false,
                    nodes: Vec::new(),
                    bindings: Vec::new(),
                    environment: HashMap::new(),
                    quantified_depth: 0,
                };
                builder.push_local(
                    String::from("x"),
                    LocalValue::Parameter(0, builder.session.bool_sort()),
                );
                let root = builder.lower(&application).unwrap();
                assert_eq!(builder.nodes[root].sort, builder.session.bool_sort());
                assert_eq!(builder.nodes.len(), depth + 1);
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

mod bit_vector;

mod bv_quantified;
mod quantified;
