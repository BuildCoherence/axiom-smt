use std::collections::HashMap;

use crate::reader::{SExpr, SExprKind, TokenKind};

use super::term::{atom, list, Refusal, Sort};

fn builtin(name: &str, real: bool) -> Option<Sort> {
    match name {
        "Bool" => Some(Sort::Bool),
        "Int" if !real => Some(Sort::Int),
        "Real" if real => Some(Sort::Real),
        _ => None,
    }
}

#[inline(always)]
pub(super) fn read(
    expression: &SExpr,
    real: bool,
    resolve: &impl Fn(&SExpr) -> Result<Sort, Refusal>,
) -> Result<Sort, Refusal> {
    if let Some(name) = atom(expression) {
        if let Some(sort) = builtin(name, real) {
            return Ok(sort);
        }
    } else if let Some([head, index, element]) = list(expression) {
        if atom(head) == Some("Array") {
            return Sort::array(read(index, real, resolve)?, read(element, real, resolve)?);
        }
    }
    resolve(expression)
}

fn symbol(expression: &SExpr) -> Option<&str> {
    match &expression.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) && !token.text.starts_with(['.', '@']) =>
        {
            Some(&token.text)
        }
        _ => None,
    }
}

#[derive(Clone)]
enum Template {
    Ground(Sort),
    Declared(String),
    Parameter(usize),
    Array(Box<Template>, Box<Template>),
}

impl Template {
    fn substitute(&self, arguments: &[Self]) -> Self {
        match self {
            Self::Ground(sort) => Self::Ground(sort.clone()),
            Self::Declared(name) => Self::Declared(name.clone()),
            Self::Parameter(index) => arguments[*index].clone(),
            Self::Array(index, element) => Self::Array(
                Box::new(index.substitute(arguments)),
                Box::new(element.substitute(arguments)),
            ),
        }
    }

    fn declared(&self) -> Option<&str> {
        match self {
            Self::Declared(name) => Some(name),
            Self::Array(index, element) => index.declared().or_else(|| element.declared()),
            Self::Ground(_) | Self::Parameter(_) => None,
        }
    }

    fn concrete(&self) -> Result<Sort, Refusal> {
        match self {
            Self::Ground(sort) => Ok(sort.clone()),
            Self::Declared(name) => Err(format!("sort {name}")),
            Self::Parameter(_) => Err("a sort parameter outside define-sort".into()),
            Self::Array(index, element) => Sort::array(index.concrete()?, element.concrete()?),
        }
    }
}

#[derive(Clone)]
struct Alias {
    arity: usize,
    body: Template,
}

#[derive(Clone, Default)]
pub(super) struct Aliases {
    aliases: Option<HashMap<String, Alias>>,
}

impl Aliases {
    fn available(&self, name: &str) -> Result<(), Refusal> {
        if matches!(name, "Bool" | "Int" | "Real" | "Array")
            || self
                .aliases
                .as_ref()
                .is_some_and(|aliases| aliases.contains_key(name))
        {
            return Err(format!("sort {name} declared twice"));
        }
        Ok(())
    }

    pub(super) fn declare(&mut self, items: &[SExpr]) -> Result<(), Refusal> {
        let [_, name, arity] = items else {
            return Err("a malformed declare-sort".into());
        };
        let name = symbol(name).ok_or("a declare-sort without a name")?;
        self.available(name)?;
        if !matches!(&arity.kind, SExprKind::Atom(token) if token.kind == TokenKind::Numeral && token.text == "0")
        {
            return Err("declare-sort needs arity zero".into());
        }
        self.aliases.get_or_insert_with(HashMap::new).insert(
            name.to_owned(),
            Alias {
                arity: 0,
                body: Template::Declared(name.to_owned()),
            },
        );
        Ok(())
    }

    pub(super) fn define(
        &mut self,
        items: &[SExpr],
        real: bool,
    ) -> Result<Option<Refusal>, Refusal> {
        let [_, name, parameters, body] = items else {
            return Err("a malformed define-sort".into());
        };
        let name = symbol(name).ok_or("a define-sort without a name")?;
        self.available(name)?;
        let SExprKind::List(parameters) = &parameters.kind else {
            return Err("malformed sort parameters".into());
        };
        let mut names = HashMap::new();
        for (index, parameter) in parameters.iter().enumerate() {
            let name = symbol(parameter).ok_or("a malformed sort parameter")?;
            if names.insert(name, index).is_some() {
                return Err(format!("sort parameter {name} declared twice"));
            }
        }
        let body = self.template(body, real, &names)?;
        let refusal = body.declared().map(|name| format!("sort {name}"));
        if parameters.is_empty() && refusal.is_none() {
            body.concrete()?;
        }
        self.aliases.get_or_insert_with(HashMap::new).insert(
            name.to_owned(),
            Alias {
                arity: parameters.len(),
                body,
            },
        );
        Ok(refusal)
    }

    pub(super) fn sort(&self, expression: &SExpr, real: bool) -> Result<Sort, Refusal> {
        read(expression, real, &|expression| {
            self.template(expression, real, &HashMap::new())?.concrete()
        })
    }

    fn template(
        &self,
        expression: &SExpr,
        real: bool,
        parameters: &HashMap<&str, usize>,
    ) -> Result<Template, Refusal> {
        let (name, arguments) = if let Some(name) = atom(expression) {
            if let Some(index) = parameters.get(name) {
                return Ok(Template::Parameter(*index));
            }
            if let Some(sort) = builtin(name, real) {
                return Ok(Template::Ground(sort));
            }
            (name, &[][..])
        } else {
            let items = list(expression).ok_or("a malformed sort")?;
            let name = atom(&items[0]).ok_or("a malformed sort name")?;
            if parameters.contains_key(name) {
                return Err("a sort parameter applied to arguments".into());
            }
            if items.len() == 1 {
                return Err("a sort application without arguments".into());
            }
            (name, &items[1..])
        };
        if name == "Array" {
            let [index, element] = arguments else {
                return Err("Array needs two sort arguments".into());
            };
            return Ok(Template::Array(
                Box::new(self.template(index, real, parameters)?),
                Box::new(self.template(element, real, parameters)?),
            ));
        }
        let alias = self
            .aliases
            .as_ref()
            .and_then(|aliases| aliases.get(name))
            .ok_or_else(|| format!("sort {name}"))?;
        if alias.arity != arguments.len() {
            return Err(format!("sort {name} needs {} arguments", alias.arity));
        }
        let arguments = arguments
            .iter()
            .map(|argument| self.template(argument, real, parameters))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(name) = arguments.iter().find_map(Template::declared) {
            return Ok(Template::Declared(name.to_owned()));
        }
        Ok(alias.body.substitute(&arguments))
    }
}
