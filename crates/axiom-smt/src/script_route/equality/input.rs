use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, TokenKind};

use super::source::{Assertion, Operator, Signature, Snapshot, Sort, Term};
use super::{poll, Result};

mod operations;

#[cfg(feature = "certify")]
mod fragment;
#[cfg(feature = "certify")]
pub(super) use fragment::Family;

const MAX_DEPTH: usize = 176;

type Scope = Vec<(String, Meaning)>;

#[derive(Clone)]
enum Meaning {
    Function(usize),
    Term(usize),
    Macro(Rc<Macro>),
}

struct Macro {
    parameters: Vec<(String, Sort)>,
    result: Sort,
    body: SExpr,
    globals: Scope,
}

struct Input<'a> {
    control: &'a CheckControl,
    real: bool,
    floating: bool,
    sorts: Vec<(String, Sort)>,
    globals: Scope,
    declarations: Vec<Signature>,
    constructors: HashSet<usize>,
    nodes: Vec<Term>,
    index: HashMap<Term, usize>,
    assertions: Vec<Assertion>,
    sort_count: usize,
    binder_count: usize,
}

fn items(form: &SExpr) -> Result<&[SExpr]> {
    match &form.kind {
        SExprKind::List(fields) => Ok(fields),
        _ => Err("input list expected".into()),
    }
}

fn identifier(form: &SExpr) -> Result<&str> {
    match &form.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::QuotedSymbol | TokenKind::SimpleSymbol
            ) =>
        {
            Ok(&token.text)
        }
        _ => Err("input identifier expected".into()),
    }
}

fn keyword(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::Reserved | TokenKind::Keyword
            ) =>
        {
            Some(&token.text)
        }
        _ => None,
    }
}

fn user(form: &SExpr) -> Result<&str> {
    let name = identifier(form)?;
    if keyword(form).is_some() && (operations::known(name) || matches!(name, "true" | "false")) {
        return Err("input theory name used as identifier".into());
    }
    Ok(name)
}

fn index(form: &SExpr) -> Result<u32> {
    match &form.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::Numeral => token
            .text
            .parse()
            .map_err(|_| "input index capacity".into()),
        _ => Err("input numeral index expected".into()),
    }
}

fn lookup<'a>(scope: &'a Scope, name: &str) -> Option<&'a Meaning> {
    scope
        .iter()
        .rev()
        .find(|(key, _)| key == name)
        .map(|(_, value)| value)
}

impl Input<'_> {
    fn tick(&self, depth: usize) -> Result<()> {
        poll(self.control)?;
        if depth > MAX_DEPTH {
            return Err("input expansion depth".into());
        }
        Ok(())
    }

    fn sort(&self, form: &SExpr, depth: usize) -> Result<Sort> {
        self.tick(depth)?;
        if let Ok(name) = identifier(form) {
            return self
                .sorts
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map(|(_, sort)| sort.clone())
                .ok_or_else(|| "input unknown sort".into());
        }
        let fields = items(form)?;
        match fields {
            [head, domain, range] if keyword(head) == Some("Array") => Ok(Sort::Array(
                Box::new(self.sort(domain, depth + 1)?),
                Box::new(self.sort(range, depth + 1)?),
            )),
            [head, name, width]
                if keyword(head) == Some("_") && keyword(name) == Some("BitVec") =>
            {
                let width = index(width)?;
                if width == 0 {
                    return Err("input empty bit-vector sort".into());
                }
                Ok(Sort::BitVec(width))
            }
            [head, name, exponent, significand]
                if self.floating
                    && keyword(head) == Some("_")
                    && keyword(name) == Some("FloatingPoint") =>
            {
                let (exponent, significand) = (index(exponent)?, index(significand)?);
                if exponent < 2 || significand < 2 {
                    return Err("input floating-point format".into());
                }
                Ok(Sort::Float(exponent, significand))
            }
            _ => Err("input unsupported sort".into()),
        }
    }

    fn node(&mut self, operator: Operator, arguments: Vec<usize>, sort: Sort) -> usize {
        let term = Term {
            operator,
            arguments,
            sort,
        };
        if let Some(&id) = self.index.get(&term) {
            return id;
        }
        let id = self.nodes.len();
        self.index.insert(term.clone(), id);
        self.nodes.push(term);
        id
    }

    fn variable(&mut self, sort: Sort) -> usize {
        let id = self.binder_count;
        self.binder_count += 1;
        self.node(Operator::Bound(id), vec![], sort)
    }

    fn fresh(&self, name: &str) -> Result<()> {
        if lookup(&self.globals, name).is_some() {
            return Err("input duplicate declaration".into());
        }
        Ok(())
    }

    fn function(&mut self, name: &str, arguments: Vec<Sort>, result: Sort) -> Result<usize> {
        self.fresh(name)?;
        let id = self.declarations.len();
        self.declarations.push(Signature { arguments, result });
        self.globals.push((name.into(), Meaning::Function(id)));
        Ok(id)
    }

    fn new_sort(&mut self, name: &str, value: Option<Sort>) -> Result<Sort> {
        if self.sorts.iter().any(|(n, _)| n == name) {
            return Err("input duplicate sort".into());
        }
        let sort = value.unwrap_or_else(|| {
            let sort = Sort::Declared(self.sort_count);
            self.sort_count += 1;
            sort
        });
        self.sorts.push((name.into(), sort.clone()));
        Ok(sort)
    }

    fn parameters(&self, form: &SExpr) -> Result<Vec<(String, Sort)>> {
        let mut parameters = Vec::new();
        for pair in items(form)? {
            let [name, sort] = items(pair)? else {
                return Err("input binder pair".into());
            };
            let name = user(name)?;
            if parameters.iter().any(|(n, _)| n == name) {
                return Err("input duplicate binder".into());
            }
            parameters.push((name.to_owned(), self.sort(sort, 0)?));
        }
        Ok(parameters)
    }

    fn label(&self, form: &SExpr) -> Result<Option<String>> {
        let Ok(fields) = items(form) else {
            return Ok(None);
        };
        if fields.first().and_then(keyword) != Some("!") {
            return Ok(None);
        }
        let attributes = fields.get(2..).ok_or("input annotation body")?;
        if attributes.len() % 2 != 0 {
            return Err("input annotation pairs".into());
        }
        let mut label = None;
        for attribute in attributes.chunks_exact(2) {
            let key = keyword(&attribute[0]).ok_or("input annotation key")?;
            if key == ":named" {
                if label.is_some() {
                    return Err("input repeated name".into());
                }
                label = Some(user(&attribute[1])?.to_owned());
            }
        }
        Ok(label)
    }

    fn datatype(&mut self, sort: Sort, form: &SExpr) -> Result<()> {
        for constructor in items(form)? {
            let fields = items(constructor)?;
            let name = user(fields.first().ok_or("input constructor name")?)?;
            let mut selectors = Vec::new();
            for selector in &fields[1..] {
                let [name, result] = items(selector)? else {
                    return Err("input selector pair".into());
                };
                selectors.push((user(name)?.to_owned(), self.sort(result, 0)?));
            }
            let id = self.function(
                name,
                selectors.iter().map(|(_, s)| s.clone()).collect(),
                sort.clone(),
            )?;
            self.constructors.insert(id);
            for (name, result) in selectors {
                self.function(&name, vec![sort.clone()], result)?;
            }
        }
        Ok(())
    }

    fn command(&mut self, form: &SExpr, occurrence: (usize, usize)) -> Result<()> {
        self.tick(0)?;
        let fields = items(form)?;
        let command = fields
            .first()
            .and_then(keyword)
            .ok_or("input command word")?;
        match (command, &fields[1..]) {
            ("declare-sort", [name, arity]) if index(arity)? == 0 => {
                self.new_sort(identifier(name)?, None)?;
            }
            ("define-sort", [name, parameters, body]) if items(parameters)?.is_empty() => {
                let sort = self.sort(body, 0)?;
                self.new_sort(identifier(name)?, Some(sort))?;
            }
            ("declare-const", [name, sort]) => {
                self.function(user(name)?, vec![], self.sort(sort, 0)?)?;
            }
            ("declare-fun", [name, parameters, result]) => {
                let parameters = items(parameters)?
                    .iter()
                    .map(|p| self.sort(p, 0))
                    .collect::<Result<_>>()?;
                self.function(user(name)?, parameters, self.sort(result, 0)?)?;
            }
            ("declare-datatype", [name, body]) => {
                let sort = self.new_sort(identifier(name)?, None)?;
                self.datatype(sort, body)?;
            }
            ("declare-datatypes", [headers, bodies]) => {
                let headers = items(headers)?;
                let bodies = items(bodies)?;
                if headers.len() != bodies.len() {
                    return Err("input datatype count".into());
                }
                let mut sorts = Vec::new();
                for header in headers {
                    let [name, arity] = items(header)? else {
                        return Err("input datatype header".into());
                    };
                    if index(arity)? != 0 {
                        return Err("input datatype parameters".into());
                    }
                    sorts.push(self.new_sort(identifier(name)?, None)?);
                }
                for (sort, body) in sorts.into_iter().zip(bodies) {
                    self.datatype(sort, body)?;
                }
            }
            ("define-fun", [name, parameters, result, body]) => {
                let name = user(name)?;
                self.fresh(name)?;
                let parameters = self.parameters(parameters)?;
                let result = self.sort(result, 0)?;
                let globals = self.globals.clone();
                let locals = parameters
                    .iter()
                    .map(|(name, sort)| (name.clone(), Meaning::Term(self.variable(sort.clone()))))
                    .collect();
                self.read(body, &locals, &globals, Some(&result), 0)?;
                self.globals.push((
                    name.into(),
                    Meaning::Macro(Rc::new(Macro {
                        parameters,
                        result,
                        body: body.clone(),
                        globals,
                    })),
                ));
            }
            ("assert", [body]) => {
                let root = self.read(body, &vec![], &self.globals.clone(), Some(&Sort::Bool), 0)?;
                let name = self.label(body)?;
                if let Some(name) = &name {
                    self.fresh(name)?;
                    self.globals.push((name.clone(), Meaning::Term(root)));
                }
                self.assertions.push(Assertion {
                    occurrence,
                    name,
                    root,
                });
            }
            _ => return Err("input unsupported command".into()),
        }
        Ok(())
    }

    fn meaning_sort(&self, meaning: &Meaning) -> Sort {
        match meaning {
            Meaning::Function(id) => self.declarations[*id].result.clone(),
            Meaning::Term(id) => self.nodes[*id].sort.clone(),
            Meaning::Macro(definition) => definition.result.clone(),
        }
    }

    fn hint(&self, form: &SExpr, locals: &Scope, globals: &Scope, depth: usize) -> Option<Sort> {
        if depth > 128 {
            return None;
        }
        match &form.kind {
            SExprKind::Atom(token) => match token.kind {
                TokenKind::Decimal => Some(Sort::Real),
                TokenKind::SimpleSymbol if matches!(token.text.as_str(), "true" | "false") => {
                    Some(Sort::Bool)
                }
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {
                    let name = user(form).ok()?;
                    lookup(locals, name)
                        .or_else(|| lookup(globals, name))
                        .map(|m| self.meaning_sort(m))
                }
                _ => None,
            },
            SExprKind::List(fields) => {
                let head = fields.first()?;
                if let Ok(name) = user(head) {
                    if let Some(meaning) = lookup(globals, name) {
                        return Some(self.meaning_sort(meaning));
                    }
                }
                let args = &fields[1..];
                match keyword(head)? {
                    "to_real" | "/" => Some(Sort::Real),
                    "to_int" | "div" | "mod" | "abs" | "ubv_to_int" => Some(Sort::Int),
                    "=" | "distinct" | "and" | "or" | "not" | "xor" | "=>" | "forall"
                    | "exists" | "<" | ">" | "<=" | ">=" | "is_int" => Some(Sort::Bool),
                    "!" | "store" => self.hint(args.first()?, locals, globals, depth + 1),
                    "select" => match self.hint(args.first()?, locals, globals, depth + 1)? {
                        Sort::Array(_, value) => Some(*value),
                        _ => None,
                    },
                    "+" | "-" | "*" | "ite" => {
                        let skip = usize::from(keyword(head) == Some("ite"));
                        self.common_hint(&args[skip..], locals, globals, depth + 1)
                    }
                    _ => None,
                }
            }
        }
    }

    fn common_hint(
        &self,
        forms: &[SExpr],
        locals: &Scope,
        globals: &Scope,
        depth: usize,
    ) -> Option<Sort> {
        let mut first = None;
        for form in forms {
            if let Some(sort) = self.hint(form, locals, globals, depth) {
                if sort == Sort::Real {
                    return Some(sort);
                }
                if first.is_none() {
                    first = Some(sort);
                }
            }
        }
        first
    }

    fn call(
        &mut self,
        meaning: &Meaning,
        forms: &[SExpr],
        locals: &Scope,
        globals: &Scope,
        depth: usize,
    ) -> Result<usize> {
        let (parameters, result) = match meaning {
            Meaning::Term(id) => {
                return if forms.is_empty() {
                    Ok(*id)
                } else {
                    Err("input value application".into())
                }
            }
            Meaning::Function(id) => (
                self.declarations[*id].arguments.clone(),
                self.declarations[*id].result.clone(),
            ),
            Meaning::Macro(definition) => (
                definition
                    .parameters
                    .iter()
                    .map(|(_, s)| s.clone())
                    .collect(),
                definition.result.clone(),
            ),
        };
        if parameters.len() != forms.len() {
            return Err("input application arity".into());
        }
        let mut arguments = Vec::new();
        for (form, sort) in forms.iter().zip(parameters) {
            arguments.push(self.read(form, locals, globals, Some(&sort), depth)?);
        }
        match meaning {
            Meaning::Function(id) => Ok(self.node(Operator::Declared(*id), arguments, result)),
            Meaning::Macro(definition) => {
                let locals = definition
                    .parameters
                    .iter()
                    .zip(arguments)
                    .map(|((name, _), id)| (name.clone(), Meaning::Term(id)))
                    .collect();
                self.read(
                    &definition.body,
                    &locals,
                    &definition.globals,
                    Some(&result),
                    depth,
                )
            }
            Meaning::Term(_) => unreachable!(),
        }
    }

    fn read(
        &mut self,
        form: &SExpr,
        locals: &Scope,
        globals: &Scope,
        expected: Option<&Sort>,
        depth: usize,
    ) -> Result<usize> {
        self.tick(depth)?;
        let id = self.expression(form, locals, globals, expected, depth + 1)?;
        if let Some(expected) = expected {
            if self.nodes[id].sort != *expected {
                if self.nodes[id].sort == Sort::Int && *expected == Sort::Real {
                    return Ok(self.node(
                        Operator::Theory("to_real".into(), vec![]),
                        vec![id],
                        Sort::Real,
                    ));
                }
                return Err("input term type".into());
            }
        }
        Ok(id)
    }

    fn expression(
        &mut self,
        form: &SExpr,
        locals: &Scope,
        globals: &Scope,
        expected: Option<&Sort>,
        depth: usize,
    ) -> Result<usize> {
        if let SExprKind::Atom(token) = &form.kind {
            let sort = match token.kind {
                TokenKind::Numeral => match expected {
                    Some(Sort::Int) => Sort::Int,
                    Some(Sort::Real) => Sort::Real,
                    _ if self.real => Sort::Real,
                    _ => Sort::Int,
                },
                TokenKind::Decimal => Sort::Real,
                TokenKind::Binary | TokenKind::Hexadecimal => {
                    let digit_width = if token.kind == TokenKind::Binary {
                        1
                    } else {
                        4
                    };
                    let width = u32::try_from(
                        token
                            .text
                            .len()
                            .checked_sub(2)
                            .ok_or("input literal prefix")?,
                    )
                    .ok()
                    .and_then(|width| width.checked_mul(digit_width))
                    .ok_or("input literal capacity")?;
                    Sort::BitVec(width)
                }
                TokenKind::SimpleSymbol if matches!(token.text.as_str(), "true" | "false") => {
                    return Ok(self.node(Operator::Bool(token.text == "true"), vec![], Sort::Bool))
                }
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {
                    let name = user(form)?;
                    let Some(meaning) = lookup(locals, name).or_else(|| lookup(globals, name))
                    else {
                        return self.rounding_mode(name, token.kind == TokenKind::SimpleSymbol);
                    };
                    return self.call(meaning, &[], locals, globals, depth);
                }
                _ => return Err("input unsupported literal kind".into()),
            };
            return Ok(self.node(Operator::Literal(token.text.clone()), vec![], sort));
        }
        let fields = items(form)?;
        let head = fields.first().ok_or("input empty expression")?;
        let arguments = &fields[1..];
        match (keyword(head), arguments) {
            (Some("!"), [body, ..]) => {
                self.label(form)?;
                return self.read(body, locals, globals, expected, depth);
            }
            (Some("let"), [bindings, body]) => {
                let mut additions = Vec::new();
                for binding in items(bindings)? {
                    let [name, value] = items(binding)? else {
                        return Err("input let pair".into());
                    };
                    let name = user(name)?;
                    if additions.iter().any(|(n, _)| n == name) {
                        return Err("input repeated let name".into());
                    }
                    let id = self.read(value, locals, globals, None, depth)?;
                    additions.push((name.to_owned(), Meaning::Term(id)));
                }
                let mut scope = locals.clone();
                scope.extend(additions);
                return self.read(body, &scope, globals, expected, depth);
            }
            (Some(kind @ ("forall" | "exists")), [parameters, body]) => {
                let parameters = self.parameters(parameters)?;
                if parameters.is_empty() {
                    return Err("input missing binder".into());
                }
                let mut scope = locals.clone();
                let mut binders = Vec::new();
                for (name, sort) in parameters {
                    let binder = self.binder_count;
                    let id = self.variable(sort.clone());
                    binders.push((binder, sort));
                    scope.push((name, Meaning::Term(id)));
                }
                let body = self.read(body, &scope, globals, Some(&Sort::Bool), depth)?;
                return Ok(self.node(
                    Operator::Quantifier(kind == "forall", binders),
                    vec![body],
                    Sort::Bool,
                ));
            }
            (Some("as"), [value, sort]) => {
                return self.read(value, locals, globals, Some(&self.sort(sort, 0)?), depth)
            }
            (Some("_"), [value, exponent, significand])
                if self.floating
                    && matches!(
                        keyword(value),
                        Some("+zero" | "-zero" | "+oo" | "-oo" | "NaN")
                    ) =>
            {
                return self.special_value(value, exponent, significand);
            }
            (Some("_"), [value, width]) => {
                let value = keyword(value).ok_or("input bit-vector value")?;
                let digits = value.strip_prefix("bv").ok_or("input bit-vector prefix")?;
                if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
                    return Err("input bit-vector digits".into());
                }
                let width = index(width)?;
                if width == 0 {
                    return Err("input empty bit-vector literal".into());
                }
                return Ok(self.node(Operator::Literal(value.into()), vec![], Sort::BitVec(width)));
            }
            _ => {}
        }
        if let Ok(name) = user(head) {
            if lookup(locals, name).is_some() {
                return Err("input local used as function".into());
            }
            if let Some(meaning) = lookup(globals, name) {
                return self.call(meaning, arguments, locals, globals, depth);
            }
        }
        if let Ok(qualified) = items(head) {
            match qualified {
                [tag, name, constructor]
                    if keyword(tag) == Some("_") && keyword(name) == Some("is") =>
                {
                    let Some(Meaning::Function(id)) = lookup(globals, user(constructor)?) else {
                        return Err("input tester declaration".into());
                    };
                    if !self.constructors.contains(id) || arguments.len() != 1 {
                        return Err("input tester arity".into());
                    }
                    let sort = self.declarations[*id].result.clone();
                    let value = self.read(&arguments[0], locals, globals, Some(&sort), depth)?;
                    return Ok(self.node(Operator::Tester(*id), vec![value], Sort::Bool));
                }
                [tag, name, sort]
                    if keyword(tag) == Some("as") && keyword(name) == Some("const") =>
                {
                    let sort = self.sort(sort, 0)?;
                    let Sort::Array(_, element) = &sort else {
                        return Err("input constant array type".into());
                    };
                    let [value] = arguments else {
                        return Err("input constant array arity".into());
                    };
                    let value = self.read(value, locals, globals, Some(element), depth)?;
                    return Ok(self.node(
                        Operator::Theory("const-array".into(), vec![]),
                        vec![value],
                        sort,
                    ));
                }
                _ => {}
            }
        }
        let (name, indices) = if let Some(name) = keyword(head) {
            (name, vec![])
        } else {
            let [tag, name, indices @ ..] = items(head)? else {
                return Err("input indexed head".into());
            };
            if keyword(tag) != Some("_") {
                return Err("input qualified operator".into());
            }
            (
                keyword(name).ok_or("input indexed name")?,
                indices.iter().map(index).collect::<Result<Vec<_>>>()?,
            )
        };
        if matches!(name, "select" | "store") {
            if !indices.is_empty() || arguments.len() != if name == "select" { 2 } else { 3 } {
                return Err("input array arity".into());
            }
            let array = self.read(&arguments[0], locals, globals, None, depth)?;
            let sort = self.nodes[array].sort.clone();
            let Sort::Array(domain, range) = &sort else {
                return Err("input array operand".into());
            };
            let subscript = self.read(&arguments[1], locals, globals, Some(domain), depth)?;
            let mut children = vec![array, subscript];
            let result = if name == "store" {
                children.push(self.read(&arguments[2], locals, globals, Some(range), depth)?);
                sort
            } else {
                *range.clone()
            };
            return Ok(self.node(Operator::Theory(name.into(), vec![]), children, result));
        }
        let hint = self.common_hint(arguments, locals, globals, 0);
        let numeric = hint
            .clone()
            .unwrap_or(if self.real { Sort::Real } else { Sort::Int });
        let operand = match name {
            "and" | "or" | "not" | "xor" | "=>" => Some(Sort::Bool),
            "=" | "distinct" => hint,
            "+" | "-" | "*" if matches!(expected, Some(Sort::Int | Sort::Real)) => {
                expected.cloned()
            }
            "+" | "-" | "*" | "<" | ">" | "<=" | ">=" => Some(numeric),
            "div" | "mod" | "abs" | "to_real" | "divisible" | "int_to_bv" => Some(Sort::Int),
            "/" | "to_int" | "is_int" => Some(Sort::Real),
            _ => None,
        };
        let branches = if name == "ite" {
            expected.cloned().or_else(|| {
                self.common_hint(arguments.get(1..).unwrap_or_default(), locals, globals, 0)
            })
        } else {
            None
        };
        let mut children = Vec::new();
        for (position, form) in arguments.iter().enumerate() {
            let context = if name == "ite" {
                if position == 0 {
                    Some(&Sort::Bool)
                } else {
                    branches.as_ref()
                }
            } else {
                operand.as_ref()
            };
            children.push(self.read(form, locals, globals, context, depth)?);
        }
        let sorts = children
            .iter()
            .map(|&id| self.nodes[id].sort.clone())
            .collect::<Vec<_>>();
        if !self.floating && operations::floating(name) {
            return Err("input floating-point operator".into());
        }
        let (operator, sort) = operations::check(name, &indices, &sorts)?;
        self.operation(operator, children, sort)
    }

    // The floating-point leaves stay out of `expression`, whose frame bounds definition recursion.
    fn rounding_mode(&mut self, name: &str, simple: bool) -> Result<usize> {
        let mode = operations::rounding(name)
            .filter(|_| self.floating && simple)
            .ok_or("input unbound identifier")?;
        Ok(self.node(
            Operator::Theory(mode.into(), vec![]),
            vec![],
            Sort::RoundingMode,
        ))
    }

    fn special_value(
        &mut self,
        value: &SExpr,
        exponent: &SExpr,
        significand: &SExpr,
    ) -> Result<usize> {
        let name = keyword(value).ok_or("input special value")?;
        let indices = vec![index(exponent)?, index(significand)?];
        let (operator, sort) = operations::check(name, &indices, &[])?;
        Ok(self.node(operator, vec![], sort))
    }

    fn operation(&mut self, operator: Operator, children: Vec<usize>, sort: Sort) -> Result<usize> {
        if children.len() > 2 {
            match &operator {
                Operator::Core(name) if name == "=>" => {
                    let last = children.len() - 1;
                    let mut root = children[last];
                    for position in (0..last).rev() {
                        poll(self.control)?;
                        root =
                            self.node(operator.clone(), vec![children[position], root], Sort::Bool);
                    }
                    return Ok(root);
                }
                Operator::Core(name) if name == "xor" => {
                    let mut root = children[0];
                    for &child in &children[1..] {
                        poll(self.control)?;
                        root = self.node(operator.clone(), vec![root, child], Sort::Bool);
                    }
                    return Ok(root);
                }
                Operator::Core(name) if name == "=" => {
                    let mut comparisons = Vec::new();
                    for position in 1..children.len() {
                        poll(self.control)?;
                        comparisons.push(self.node(
                            operator.clone(),
                            vec![children[position - 1], children[position]],
                            Sort::Bool,
                        ));
                    }
                    return Ok(self.node(Operator::Core("and".into()), comparisons, Sort::Bool));
                }
                _ => {}
            }
        }
        Ok(self.node(operator, children, sort))
    }
}

pub(super) fn check(
    snapshot: &Snapshot,
    logic: &str,
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> Result<()> {
    let mut input = Input {
        control,
        real: logic.contains('R') && !logic.contains('I'),
        floating: logic.contains("FP"),
        sorts: vec![
            ("Bool".into(), Sort::Bool),
            ("Int".into(), Sort::Int),
            ("Real".into(), Sort::Real),
        ],
        globals: vec![],
        declarations: vec![],
        constructors: HashSet::new(),
        nodes: vec![],
        index: HashMap::new(),
        assertions: vec![],
        sort_count: 0,
        binder_count: 0,
    };
    if input.floating {
        input.sorts.extend(
            [
                (5, 11, "Float16"),
                (8, 24, "Float32"),
                (11, 53, "Float64"),
                (15, 113, "Float128"),
            ]
            .map(|(exponent, significand, name)| {
                (name.to_owned(), Sort::Float(exponent, significand))
            }),
        );
        input
            .sorts
            .push(("RoundingMode".into(), Sort::RoundingMode));
    }
    for (level, commands) in levels.iter().enumerate() {
        for (ordinal, command) in commands.iter().enumerate() {
            input.command(command, (level, ordinal))?;
        }
    }
    if snapshot.declarations != input.declarations
        || snapshot.constructors != input.constructors
        || snapshot.assertions.len() != input.assertions.len()
    {
        return Err("input declarations or assertion count mismatch".into());
    }
    let mut correspondence = Vec::new();
    let mut seen = HashSet::new();
    for term in &snapshot.terms {
        poll(control)?;
        let mut key = term.clone();
        key.arguments = term
            .arguments
            .iter()
            .map(|&id| {
                correspondence
                    .get(id)
                    .copied()
                    .ok_or_else(|| "input non-topological child".into())
            })
            .collect::<Result<_>>()?;
        let &id = input
            .index
            .get(&key)
            .ok_or("input captured node mismatch")?;
        if !seen.insert(id) {
            return Err("input duplicate captured node".into());
        }
        correspondence.push(id);
    }
    if seen.len() != input.nodes.len() {
        return Err("input missing captured node".into());
    }
    for (captured, original) in snapshot.assertions.iter().zip(&input.assertions) {
        poll(control)?;
        if captured.occurrence != original.occurrence
            || captured.name != original.name
            || correspondence.get(captured.root) != Some(&original.root)
        {
            return Err("input captured assertion mismatch".into());
        }
    }
    Ok(())
}
