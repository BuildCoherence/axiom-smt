use super::*;
use crate::elaboration::real_syntax::RealSyntaxEnvironment;
use crate::reader::{SExpr, SExprKind, TokenKind};
use std::sync::Arc;

type Scope = Vec<(Arc<str>, Rc<Expression>, usize)>;

fn atom(form: &SExpr) -> Result<&str, String> {
    match &form.kind {
        SExprKind::Atom(token) => Ok(token.text.as_str()),
        _ => Err("source atom expected".into()),
    }
}

fn symbol(form: &SExpr) -> Result<&str, String> {
    match &form.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Ok(&token.text)
        }
        _ => Err("source symbol expected".into()),
    }
}

fn list(form: &SExpr) -> Result<&[SExpr], String> {
    match &form.kind {
        SExprKind::List(children) => Ok(children),
        _ => Err("source list expected".into()),
    }
}

struct Reader<'a> {
    environment: &'a RealSyntaxEnvironment,
    names: &'a dyn Fn(usize) -> Result<String, String>,
    control: &'a CheckControl,
    remaining: usize,
    divisions: bool,
    calls: HashMap<(usize, Vec<Rc<Expression>>), Rc<Expression>>,
}

impl Reader<'_> {
    fn charge_scope(&mut self, count: usize, depth: usize) -> Result<(), String> {
        tick(self.control, depth)?;
        self.remaining = self
            .remaining
            .checked_sub(count)
            .ok_or("source scope budget")?;
        self.control.account_work(count);
        tick(self.control, depth)
    }

    fn copy_scope(&mut self, scope: &Scope, depth: usize) -> Result<Scope, String> {
        self.charge_scope(scope.len(), depth)?;
        let mut copied = Vec::new();
        copied
            .try_reserve(scope.len())
            .map_err(|_| "source scope allocation")?;
        copied.extend(
            scope
                .iter()
                .map(|(name, value, level)| (Arc::clone(name), Rc::clone(value), *level)),
        );
        Ok(copied)
    }

    fn numeric_sort(&self) -> Result<Ty, String> {
        match self.environment.logic {
            RealSyntaxLogic::QfLia
            | RealSyntaxLogic::QfNia
            | RealSyntaxLogic::QfUflia
            | RealSyntaxLogic::QfUfidl => Ok(Ty::Integer),
            RealSyntaxLogic::QfLra | RealSyntaxLogic::QfNra | RealSyntaxLogic::QfUflra => {
                Ok(Ty::Real)
            }
            _ => Err("source arithmetic dialect".into()),
        }
    }

    fn sort(&self, form: &SExpr) -> Result<Ty, String> {
        match symbol(form)? {
            "Bool" => Ok(Ty::Boolean),
            "Int" if self.numeric_sort()? == Ty::Integer => Ok(Ty::Integer),
            "Real" if self.numeric_sort()? == Ty::Real => Ok(Ty::Real),
            name => self
                .environment
                .sort_by_name
                .get(name)
                .copied()
                .map(Ty::Uninterpreted)
                .ok_or_else(|| "source binder sort".into()),
        }
    }

    fn read(
        &mut self,
        form: &SExpr,
        scope: &Scope,
        binders: usize,
        definitions: usize,
        depth: usize,
    ) -> Result<Expression, String> {
        tick(self.control, depth)?;
        self.remaining = self.remaining.checked_sub(1).ok_or("source node budget")?;
        if let SExprKind::Atom(token) = &form.kind {
            let name = token.text.as_str();
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) {
                if let Some((_, value, level)) =
                    scope.iter().rev().find(|(n, _, _)| n.as_ref() == name)
                {
                    return value.shifted(
                        binders.checked_sub(*level).ok_or("source scope")?,
                        0,
                        self.control,
                        &mut self.remaining,
                        depth + 1,
                    );
                }
            }
            if matches!(token.kind, TokenKind::Numeral | TokenKind::Decimal) {
                let (whole, fraction) = name.split_once('.').unwrap_or((name, ""));
                if whole.is_empty()
                    || !whole
                        .bytes()
                        .chain(fraction.bytes())
                        .all(|b| b.is_ascii_digit())
                {
                    return Err("source numeral".into());
                }
                let digits = rug::Integer::from_str_radix(&format!("{whole}{fraction}"), 10)
                    .map_err(|_| "source numeral digits")?;
                let mut scale = rug::Integer::from(1);
                for _ in fraction.bytes() {
                    scale *= 10;
                }
                let ty = if token.kind == TokenKind::Decimal {
                    Ty::Real
                } else {
                    self.numeric_sort()?
                };
                return number(Rational::from((digits, scale)), ty);
            }
            if matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::Reserved)
                && matches!(name, "true" | "false")
            {
                return application(
                    if name == "true" { Op::True } else { Op::False },
                    Ty::Boolean,
                    Vec::new(),
                );
            }
            if !matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) {
                return Err("source nonsymbol atom".into());
            }
            return self.call(name, Vec::new(), definitions, depth + 1);
        }
        let children = list(form)?;
        let first = children.first().ok_or("source empty application")?;
        if let SExprKind::List(_) = first.kind {
            let [qualifier, name, sort] = list(first)? else {
                return Err("source qualified head".into());
            };
            if !matches!(&qualifier.kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "as")
            {
                return Err("source unsupported qualified head".into());
            }
            let name = symbol(name)?;
            if scope.iter().any(|(bound, _, _)| bound.as_ref() == name) {
                return Err("source qualified bound name applied".into());
            }
            let arguments = children[1..]
                .iter()
                .map(|child| self.read(child, scope, binders, definitions, depth + 1))
                .collect::<Result<Vec<_>, _>>()?;
            let value = self.call(name, arguments, definitions, depth + 1)?;
            if value.sort() != self.sort(sort)? {
                return Err("source qualified result sort".into());
            }
            return Ok(value);
        }
        let head = atom(first)?;
        if !matches!(&first.kind, SExprKind::Atom(token) if matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved))
        {
            return Err("source nonsymbol head".into());
        }
        let reserved =
            matches!(&first.kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved);
        match (head, reserved) {
            ("as", true) => {
                let [_, name, sort] = children else {
                    return Err("source qualified identifier".into());
                };
                symbol(name)?;
                let value = self.read(name, scope, binders, definitions, depth + 1)?;
                if value.sort() != self.sort(sort)? {
                    return Err("source qualified identifier sort".into());
                }
                Ok(value)
            }
            ("!", true) => self.read(
                children.get(1).ok_or("source annotation body")?,
                scope,
                binders,
                definitions,
                depth + 1,
            ),
            ("let", true) => {
                let [_, declarations, body] = children else {
                    return Err("source let arity".into());
                };
                let mut inner = self.copy_scope(scope, depth + 1)?;
                let mut names = std::collections::HashSet::new();
                for declaration in list(declarations)? {
                    self.charge_scope(1, depth + 1)?;
                    let [name, value] = list(declaration)? else {
                        return Err("source let pair".into());
                    };
                    let name = symbol(name)?;
                    if !names.insert(name) {
                        return Err("source duplicate let name".into());
                    }
                    let value = self.read(value, scope, binders, definitions, depth + 1)?;
                    inner.push((Arc::from(name), Rc::new(value), binders));
                }
                self.read(body, &inner, binders, definitions, depth + 1)
            }
            ("forall" | "exists", true) => {
                let [_, declarations, body] = children else {
                    return Err("source quantifier arity".into());
                };
                let mut inner = self.copy_scope(scope, depth + 1)?;
                let mut sorts = Vec::new();
                let mut names = std::collections::HashSet::new();
                for declaration in list(declarations)? {
                    self.charge_scope(1, depth + 1)?;
                    let [name, sort] = list(declaration)? else {
                        return Err("source binder pair".into());
                    };
                    let name = symbol(name)?;
                    if !names.insert(name) {
                        return Err("source duplicate binder".into());
                    }
                    let sort = self.sort(sort)?;
                    sorts.push(sort);
                    inner.push((
                        Arc::from(name),
                        Rc::new(Expression::Bound(0, sort)),
                        binders + sorts.len(),
                    ));
                }
                if sorts.is_empty() {
                    return Err("source empty quantifier".into());
                }
                let mut body =
                    self.read(body, &inner, binders + sorts.len(), definitions, depth + 1)?;
                if body.sort() != Ty::Boolean {
                    return Err("source quantifier body sort".into());
                }
                for sort in sorts.into_iter().rev() {
                    body = Expression::Quantifier(head == "forall", sort, Box::new(body));
                }
                Ok(body)
            }
            _ => {
                if scope.iter().any(|(name, _, _)| name.as_ref() == head) {
                    return Err("source bound name applied".into());
                }
                let arguments = children[1..]
                    .iter()
                    .map(|child| self.read(child, scope, binders, definitions, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                self.call(head, arguments, definitions, depth + 1)
            }
        }
    }

    fn call(
        &mut self,
        name: &str,
        arguments: Vec<Expression>,
        definitions: usize,
        depth: usize,
    ) -> Result<Expression, String> {
        tick(self.control, depth)?;
        if let Some(&id) = self.environment.definition_by_name.get(name) {
            if id >= definitions {
                return Err("source recursive definition".into());
            }
            let definition = &self.environment.definitions[id];
            if definition.params.len() != arguments.len()
                || definition
                    .params
                    .iter()
                    .zip(&arguments)
                    .any(|((_, sort), value)| *sort != value.sort())
            {
                return Err("source definition arguments".into());
            }
            let key = (id, arguments.into_iter().map(Rc::new).collect::<Vec<_>>());
            if let Some(value) = self.calls.get(&key) {
                return value.shifted(0, 0, self.control, &mut self.remaining, depth + 1);
            }
            self.charge_scope(key.1.len(), depth + 1)?;
            let scope = definition
                .params
                .iter()
                .zip(&key.1)
                .map(|((name, _), value)| (Arc::clone(name), Rc::clone(value), 0))
                .collect();
            let value = self.read(&definition.body, &scope, 0, id, depth + 1)?;
            if value.sort() != definition.result_sort {
                return Err("source definition result".into());
            }
            let cached = value.shifted(0, 0, self.control, &mut self.remaining, depth + 1)?;
            self.calls.insert(key, Rc::new(cached));
            return Ok(value);
        }
        if let Some(&id) = self.environment.symbol_by_name.get(name) {
            let symbol = &self.environment.symbols[id];
            if symbol.arg_sorts.len() != arguments.len()
                || symbol
                    .arg_sorts
                    .iter()
                    .zip(&arguments)
                    .any(|(sort, value)| *sort != value.sort())
            {
                return Err("source function arguments".into());
            }
            return Ok(if arguments.is_empty() {
                Expression::Variable((self.names)(id)?, symbol.result_sort)
            } else {
                Expression::Function(id, symbol.result_sort, arguments)
            });
        }
        let operator = match name {
            "true" => Op::True,
            "false" => Op::False,
            "not" => Op::Not,
            "and" => Op::And,
            "or" => Op::Or,
            "xor" => Op::Xor,
            "=>" => Op::Implies,
            "=" => Op::Equal,
            "distinct" => Op::Distinct,
            "ite" => Op::Ite,
            "+" => Op::Add,
            "-" => Op::Sub,
            "*" => Op::Mul,
            "/" => Op::Div,
            "div" if self.divisions => Op::IntegerDiv,
            "mod" if self.divisions => Op::Mod,
            "abs" => Op::Abs,
            "<" => Op::Lt,
            "<=" => Op::Leq,
            ">" => Op::Gt,
            ">=" => Op::Geq,
            _ => return Err("source unsupported operator".into()),
        };
        let sort = match operator {
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::IntegerDiv | Op::Mod | Op::Abs => {
                self.numeric_sort()?
            }
            Op::Ite => arguments.get(1).ok_or("source ite arity")?.sort(),
            _ => Ty::Boolean,
        };
        if self.divisions {
            elimination::application(operator, sort, arguments)
        } else {
            application(operator, sort, arguments)
        }
    }
}

pub(super) fn read(
    form: &SExpr,
    environment: &RealSyntaxEnvironment,
    names: &dyn Fn(usize) -> Result<String, String>,
    control: &CheckControl,
) -> Result<Expression, String> {
    Reader {
        environment,
        names,
        control,
        remaining: NODE_BUDGET,
        divisions: environment.logic == RealSyntaxLogic::QfNia,
        calls: HashMap::new(),
    }
    .read(form, &Vec::new(), 0, environment.definitions.len(), 0)
}

pub(super) fn read_elimination(
    form: &SExpr,
    environment: &RealSyntaxEnvironment,
    names: &dyn Fn(usize) -> Result<String, String>,
    control: &CheckControl,
) -> Result<Expression, String> {
    Reader {
        environment,
        names,
        control,
        remaining: NODE_BUDGET,
        divisions: true,
        calls: HashMap::new(),
    }
    .read(form, &Vec::new(), 0, environment.definitions.len(), 0)
}
