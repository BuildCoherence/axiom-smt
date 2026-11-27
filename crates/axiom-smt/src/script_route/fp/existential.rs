use std::collections::{HashMap, HashSet};

use crate::certify::fp::{atom, items, reserved, symbol};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, Token, TokenKind};

const MAX_WITNESS_DEPTH: usize = 512;

pub(super) struct Prepared {
    pub(super) commands: Vec<SExpr>,
    pub(super) names: Vec<String>,
}

struct Builder<'a> {
    used: HashSet<String>,
    definitions: HashSet<String>,
    declarations: Vec<SExpr>,
    names: Vec<String>,
    control: &'a CheckControl,
}

fn node(template: &SExpr, text: &str, kind: TokenKind) -> SExpr {
    SExpr {
        span: template.span.clone(),
        kind: SExprKind::Atom(Token {
            text: text.into(),
            kind,
            span: template.span.clone(),
        }),
    }
}

fn list(template: &SExpr, children: Vec<SExpr>) -> SExpr {
    SExpr {
        span: template.span.clone(),
        kind: SExprKind::List(children),
    }
}

pub(super) fn prepare(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Prepared>, String> {
    let mut builder = Builder {
        used: HashSet::new(),
        definitions: HashSet::new(),
        declarations: Vec::new(),
        names: Vec::new(),
        control,
    };
    let mut quantified = false;
    let mut pending = commands.to_vec();
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        match &expr.kind {
            SExprKind::Atom(token) => {
                builder.used.insert(token.text.clone());
                quantified |= token.kind == TokenKind::Reserved
                    && matches!(token.text.as_str(), "exists" | "forall");
            }
            SExprKind::List(children) => pending.extend(children),
        }
    }
    if !quantified {
        return Ok(None);
    }
    for command in commands {
        let xs = items(command)?;
        if xs.first().and_then(atom) == Some("define-fun") && xs.len() == 5 {
            builder.definitions.insert(symbol(&xs[1])?.into());
        }
    }
    let mut result = Vec::new();
    for command in commands {
        let xs = items(command)?;
        if xs.first().and_then(atom) == Some("assert") && xs.len() == 2 {
            let body = builder.term(&xs[1], Some(true), &HashMap::new(), 0)?;
            result.append(&mut builder.declarations);
            result.push(list(command, vec![xs[0].clone(), body]));
        } else {
            result.push((*command).clone());
        }
    }
    Ok(Some(Prepared {
        commands: result,
        names: builder.names,
    }))
}

impl Builder<'_> {
    fn term(
        &mut self,
        expr: &SExpr,
        polarity: Option<bool>,
        locals: &HashMap<String, SExpr>,
        depth: usize,
    ) -> Result<SExpr, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if depth > MAX_WITNESS_DEPTH {
            return Err("FP witness nesting limit".into());
        }
        let SExprKind::List(xs) = &expr.kind else {
            return Ok(atom(expr)
                .and_then(|n| locals.get(n))
                .unwrap_or(expr)
                .clone());
        };
        let Some(head) = xs.first() else {
            return Ok(expr.clone());
        };
        let op = atom(head);
        if reserved(head, "forall") || reserved(head, "exists") {
            if xs.len() != 3 || polarity != Some(op == Some("exists")) {
                return Err("FP quantifier is not a positive existential".into());
            }
            let mut inner = locals.clone();
            let mut bound = HashSet::new();
            for binder in items(&xs[1])? {
                let pair = items(binder)?;
                if pair.len() != 2 || !bound.insert(symbol(&pair[0])?.to_owned()) {
                    return Err("invalid FP witness binder".into());
                }
                let mut ordinal = self.names.len();
                let name = loop {
                    let name = format!("@fp-witness{ordinal}");
                    if self.used.insert(name.clone()) {
                        break name;
                    }
                    ordinal += 1;
                };
                let value = node(&pair[0], &name, TokenKind::QuotedSymbol);
                self.declarations.push(list(
                    expr,
                    vec![
                        node(expr, "declare-const", TokenKind::SimpleSymbol),
                        value.clone(),
                        pair[1].clone(),
                    ],
                ));
                self.names.push(name);
                inner.insert(symbol(&pair[0])?.into(), value);
            }
            if bound.is_empty() {
                return Err("empty FP witness block".into());
            }
            return self.term(&xs[2], polarity, &inner, depth + 1);
        }
        if reserved(head, "let") && xs.len() == 3 {
            let mut inner = locals.clone();
            let mut bindings = Vec::new();
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("invalid FP let binding".into());
                }
                inner.remove(symbol(&pair[0])?);
                bindings.push(list(
                    binding,
                    vec![
                        pair[0].clone(),
                        self.term(&pair[1], None, locals, depth + 1)?,
                    ],
                ));
            }
            let body = self.term(&xs[2], polarity, &inner, depth + 1)?;
            return Ok(list(expr, vec![head.clone(), list(&xs[1], bindings), body]));
        }
        if reserved(head, "!") && xs.len() >= 2 {
            let mut children = xs.to_vec();
            children[1] = self.term(&xs[1], polarity, locals, depth + 1)?;
            return Ok(list(expr, children));
        }
        let op = op.filter(|name| !self.definitions.contains(*name));
        let mut children = vec![head.clone()];
        for (index, child) in xs.iter().enumerate().skip(1) {
            let child_polarity = match op {
                Some("and" | "or") => polarity,
                Some("not") if xs.len() == 2 => polarity.map(|p| !p),
                Some("=>") if xs.len() >= 3 => {
                    if index == xs.len() - 1 {
                        polarity
                    } else {
                        polarity.map(|p| !p)
                    }
                }
                Some("ite") if xs.len() == 4 && index > 1 => polarity,
                _ => None,
            };
            children.push(self.term(child, child_polarity, locals, depth + 1)?);
        }
        Ok(list(expr, children))
    }
}
