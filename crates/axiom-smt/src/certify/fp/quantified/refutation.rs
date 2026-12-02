use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::super::{atom, finite, items, parse, reserved, symbol, Environment, Value};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, Token, TokenKind};
use crate::term::floating_point::Sort;

const MAX_DEPTH: usize = 128;
const MAX_BLOCKS: usize = 32;
const MAX_INSTANCES: usize = 32;
const MAX_PREPARATION: usize = 131072;

mod terms;

pub(super) fn copy(expr: &SExpr, control: &CheckControl) -> Result<SExpr, String> {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if let SExprKind::List(xs) = &expr.kind {
            pending.extend(xs);
        }
    }
    Ok(expr.clone())
}

pub(super) fn generated_name(name: &str) -> bool {
    matches!(
        name,
        "not"
            | "=>"
            | "="
            | "fp"
            | "true"
            | "false"
            | "RNE"
            | "RNA"
            | "RTP"
            | "RTN"
            | "RTZ"
            | "/"
            | "-"
    )
}

#[derive(Clone)]
struct FlatTemplate {
    proxy: SExpr,
    binder: (String, Sort),
    body: Rc<SExpr>,
    locals: HashMap<String, Rc<SExpr>>,
    existential: bool,
    depth: usize,
    remaining: usize,
}

struct Builder<'a> {
    control: &'a CheckControl,
    env: Environment,
    used: HashSet<String>,
    candidates: HashMap<Sort, Vec<SExpr>>,
    terms: HashMap<Sort, Vec<SExpr>>,
    carriers: bool,
    reflected: bool,
    generated: Vec<SExpr>,
    ordinal: usize,
    blocks: usize,
    flat: Vec<FlatTemplate>,
}

pub(super) fn node(template: &SExpr, text: &str, kind: TokenKind) -> SExpr {
    SExpr {
        span: template.span.clone(),
        kind: SExprKind::Atom(Token {
            text: text.into(),
            kind,
            span: template.span.clone(),
        }),
    }
}

pub(super) fn list(template: &SExpr, children: Vec<SExpr>) -> SExpr {
    SExpr {
        span: template.span.clone(),
        kind: SExprKind::List(children),
    }
}

pub(super) fn call(template: &SExpr, name: &str, arguments: Vec<SExpr>) -> SExpr {
    let mut children = vec![node(template, name, TokenKind::SimpleSymbol)];
    children.extend(arguments);
    list(template, children)
}

pub(super) fn has_quantifier(expr: &SExpr, control: &CheckControl) -> Result<bool, String> {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if let SExprKind::List(xs) = &expr.kind {
            if xs
                .first()
                .is_some_and(|h| reserved(h, "forall") || reserved(h, "exists"))
            {
                return Ok(true);
            }
            pending.extend(xs);
        }
    }
    Ok(false)
}

pub(super) fn prepare(commands: &[&SExpr], control: &CheckControl) -> Result<Vec<SExpr>, String> {
    prepare_inner(commands, control, None, false)
}

pub(super) fn prepare_with_carriers(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Vec<SExpr>>, String> {
    let terms = terms::collect(commands, control)?;
    if terms.is_empty() {
        return Ok(None);
    }
    prepare_inner(commands, control, Some(terms), false).map(Some)
}

pub(super) fn prepare_with_reflected(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Vec<SExpr>>, String> {
    prepare_inner(commands, control, None, true).map(Some)
}

fn prepare_inner(
    commands: &[&SExpr],
    control: &CheckControl,
    terms: Option<HashMap<Sort, Vec<SExpr>>>,
    reflected: bool,
) -> Result<Vec<SExpr>, String> {
    let mut builder = Builder {
        control,
        env: Environment::default(),
        used: HashSet::new(),
        candidates: HashMap::new(),
        carriers: terms.is_some(),
        reflected,
        terms: terms.unwrap_or_default(),
        generated: Vec::new(),
        ordinal: 0,
        blocks: 0,
        flat: Vec::new(),
    };
    let mut pending = commands.to_vec();
    let mut quantified = false;
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        match &expr.kind {
            SExprKind::Atom(token) => {
                builder.used.insert(token.text.clone());
            }
            SExprKind::List(xs) => pending.extend(xs),
        }
        quantified |= matches!(&expr.kind, SExprKind::List(xs) if xs.first().is_some_and(|head| reserved(head, "forall") || reserved(head, "exists")));
    }
    if !quantified {
        return Ok(commands.iter().map(|command| (*command).clone()).collect());
    }
    let mut result = Vec::new();
    for command in commands {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(command)?;
        match (xs.first().and_then(atom), xs.len()) {
            (Some("define-sort"), 4) if items(&xs[2])?.is_empty() => {
                let sort = builder.env.read_sort(&xs[3])?;
                builder.env.aliases.insert(symbol(&xs[1])?.into(), sort);
            }
            (Some("declare-const"), 3) | (Some("declare-fun"), 4) => {
                if generated_name(symbol(&xs[1])?) {
                    return Err("quantified FP connective shadowing".into());
                }
                if xs.len() == 3 || items(&xs[2])?.is_empty() {
                    let sort = builder.env.read_sort(xs.last().unwrap())?;
                    builder
                        .candidates
                        .entry(sort)
                        .or_default()
                        .push(xs[1].clone());
                    if builder.reflected && matches!(sort, Sort::Float(_)) {
                        let pool = builder.terms.entry(sort).or_default();
                        pool.insert(0, call(command, "fp.neg", vec![xs[1].clone()]));
                        pool.truncate(MAX_INSTANCES);
                    }
                    if builder.carriers {
                        if let Sort::Float(format) = sort {
                            let bits = builder.fresh(command, Sort::Bits(format.width()))?;
                            let indexed = parse(&format!(
                                "(_ to_fp {} {})",
                                format.exponent, format.precision
                            ))?
                            .remove(0);
                            let view = list(command, vec![indexed, bits.clone()]);
                            builder.assert(command, call(command, "=", vec![view, xs[1].clone()]));
                            let pool = builder.terms.entry(Sort::Bits(format.width())).or_default();
                            if pool.len() < MAX_INSTANCES {
                                pool.insert(0, bits);
                            }
                        }
                    }
                }
            }
            (Some("define-fun"), 5) => {
                if generated_name(symbol(&xs[1])?) {
                    return Err("quantified FP connective shadowing".into());
                }
                if has_quantifier(&xs[4], control)? {
                    return Err("quantified FP definitions are unavailable".into());
                }
                if items(&xs[2])?.is_empty() {
                    let sort = builder.env.read_sort(&xs[3])?;
                    builder
                        .candidates
                        .entry(sort)
                        .or_default()
                        .push(xs[1].clone());
                }
            }
            (Some("assert"), 2) => {
                let body = builder.term(&xs[1], &HashMap::new(), 0)?;
                result.append(&mut builder.generated);
                result.push(list(command, vec![xs[0].clone(), body]));
                continue;
            }
            _ => {}
        }
        result.push((*command).clone());
    }
    Ok(result)
}

impl Builder<'_> {
    fn copy(&self, expr: &SExpr) -> Result<SExpr, String> {
        copy(expr, self.control)
    }

    fn fresh(&mut self, template: &SExpr, sort: Sort) -> Result<SExpr, String> {
        let name = loop {
            let name = format!("@fp-quant{}", self.ordinal);
            self.ordinal += 1;
            if self.used.insert(name.clone()) {
                break name;
            }
        };
        let value = node(template, &name, TokenKind::QuotedSymbol);
        let sort = parse(&sort.text())?.remove(0);
        self.generated
            .push(call(template, "declare-const", vec![value.clone(), sort]));
        Ok(value)
    }

    fn assert(&mut self, template: &SExpr, body: SExpr) {
        self.generated.push(call(template, "assert", vec![body]));
    }

    fn choices(&self, sort: Sort) -> Result<Vec<SExpr>, String> {
        let values = literal_choices(sort)?;
        let mut result = self.terms.get(&sort).cloned().unwrap_or_default();
        result.extend(
            values
                .into_iter()
                .map(|v| parse(&v.text()).map(|mut xs| xs.remove(0)))
                .collect::<Result<Vec<_>, _>>()?,
        );
        result.truncate(MAX_INSTANCES);
        if let Some(source) = self.candidates.get(&sort) {
            result.extend(source.iter().take(MAX_INSTANCES - result.len()).cloned());
        }
        Ok(result)
    }

    fn term(
        &mut self,
        expr: &SExpr,
        locals: &HashMap<String, Rc<SExpr>>,
        depth: usize,
    ) -> Result<SExpr, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if depth > MAX_DEPTH {
            return Err("quantified FP refutation depth".into());
        }
        let SExprKind::List(xs) = &expr.kind else {
            return self.copy(
                atom(expr)
                    .and_then(|n| locals.get(n))
                    .map(Rc::as_ref)
                    .unwrap_or(expr),
            );
        };
        let Some(head) = xs.first() else {
            return Err("empty quantified FP term".into());
        };
        if reserved(head, "exists") || reserved(head, "forall") {
            if xs.len() != 3 {
                return Err("invalid quantified FP refutation".into());
            }
            self.blocks += 1;
            if self.blocks > MAX_BLOCKS {
                return Err("quantified FP refutation block limit".into());
            }
            let mut binders = Vec::new();
            let mut names = HashSet::new();
            for binder in items(&xs[1])? {
                let pair = items(binder)?;
                if pair.len() != 2 || !names.insert(symbol(&pair[0])?.to_owned()) {
                    return Err("invalid quantified FP refutation binder".into());
                }
                let sort = self.env.read_sort(&pair[1])?;
                let choices = self.choices(sort)?;
                binders.push((symbol(&pair[0])?.to_owned(), sort, choices));
            }
            if binders.is_empty() {
                return Err("empty quantified FP refutation block".into());
            }
            let proxy = self.fresh(expr, Sort::Bool)?;
            let mut inner = locals.clone();
            for (name, sort, _) in &binders {
                let value = self.fresh(expr, *sort)?;
                if self.reflected && matches!(sort, Sort::Float(_)) {
                    // Later blocks may instantiate at earlier witnesses; these
                    // are ground terms, not equalities between the witnesses.
                    let negation = call(expr, "fp.neg", vec![value.clone()]);
                    {
                        let pool = self.candidates.entry(*sort).or_default();
                        pool.push(value.clone());
                        pool.push(negation.clone());
                    }
                    self.backfill_at(expr, *sort, &negation)?;
                    self.backfill_at(expr, *sort, &value)?;
                }
                inner.insert(name.clone(), Rc::new(value));
            }
            let body = self.term(&xs[2], &inner, depth + 1)?;
            let existential = reserved(head, "exists");
            let (premise, consequence) = if existential {
                (proxy.clone(), body)
            } else {
                (
                    call(expr, "not", vec![proxy.clone()]),
                    call(expr, "not", vec![body]),
                )
            };
            self.assert(expr, call(expr, "=>", vec![premise, consequence]));
            let mut flat_index = None;
            if self.reflected
                && binders.len() == 1
                && matches!(binders[0].1, Sort::Float(_))
                && !has_quantifier(&xs[2], self.control)?
            {
                let body_copy = self.copy(&xs[2])?;
                flat_index = Some(self.flat.len());
                self.flat.push(FlatTemplate {
                    proxy: proxy.clone(),
                    binder: (binders[0].0.clone(), binders[0].1),
                    body: Rc::new(body_copy),
                    locals: locals.clone(),
                    existential,
                    depth,
                    remaining: MAX_INSTANCES,
                });
            }
            let mut indices = vec![0; binders.len()];
            for _ in 0..MAX_INSTANCES {
                let mut inner = locals.clone();
                for ((name, _, choices), index) in binders.iter().zip(&indices) {
                    inner.insert(name.clone(), Rc::new(choices[*index].clone()));
                }
                let body = self.term(&xs[2], &inner, depth + 1)?;
                let (premise, consequence) = if existential {
                    (body, proxy.clone())
                } else {
                    (proxy.clone(), body)
                };
                self.assert(expr, call(expr, "=>", vec![premise, consequence]));
                if let Some(index) = flat_index {
                    if let Some(template) = self.flat.get_mut(index) {
                        template.remaining = template.remaining.saturating_sub(1);
                    }
                }
                let mut position = indices.len();
                loop {
                    if position == 0 {
                        return Ok(proxy);
                    }
                    position -= 1;
                    indices[position] += 1;
                    if indices[position] < binders[position].2.len() {
                        break;
                    }
                    indices[position] = 0;
                }
            }
            return Ok(proxy);
        }
        if reserved(head, "let") && xs.len() == 3 {
            let mut bindings = HashMap::new();
            for binder in items(&xs[1])? {
                let pair = items(binder)?;
                if pair.len() != 2 || bindings.contains_key(symbol(&pair[0])?) {
                    return Err("invalid quantified FP refutation let".into());
                }
                bindings.insert(
                    symbol(&pair[0])?.to_owned(),
                    Rc::new(self.term(&pair[1], locals, depth + 1)?),
                );
            }
            let mut inner = locals.clone();
            inner.extend(bindings);
            return self.term(&xs[2], &inner, depth + 1);
        }
        if reserved(head, "!") && xs.len() >= 2 {
            return self.term(&xs[1], locals, depth + 1);
        }
        if atom(head).is_some_and(|name| locals.contains_key(name)) {
            return Err("quantified FP scalar used as an application".into());
        }
        let mut children = vec![head.clone()];
        for child in xs.iter().skip(1) {
            children.push(self.term(child, locals, depth + 1)?);
        }
        Ok(list(expr, children))
    }

    // Flat bodies create no fresh witnesses while adding these ground instances.
    fn backfill_at(
        &mut self,
        expr: &SExpr,
        sort: Sort,
        instantiation: &SExpr,
    ) -> Result<(), String> {
        if self.flat.is_empty() {
            return Ok(());
        }
        let count = self.flat.len();
        for index in 0..count {
            if self.flat[index].remaining == 0 || self.flat[index].binder.1 != sort {
                continue;
            }
            let template = self.flat[index].clone();
            let mut inner = template.locals.clone();
            inner.insert(template.binder.0.clone(), Rc::new(instantiation.clone()));
            let body = self.term(&template.body, &inner, template.depth + 1)?;
            let (premise, consequence) = if template.existential {
                (body, template.proxy.clone())
            } else {
                (template.proxy.clone(), body)
            };
            self.assert(expr, call(expr, "=>", vec![premise, consequence]));
            self.flat[index].remaining -= 1;
        }
        Ok(())
    }
}

pub(super) fn literal_choices(sort: Sort) -> Result<Vec<Value>, String> {
    Ok(match sort {
        Sort::Bool => vec![Value::Boolean(false), Value::Boolean(true)],
        Sort::Bits(width) => {
            let sign = rug::Integer::from(1) << (width - 1);
            let ones = (rug::Integer::from(1) << width) - 1;
            vec![
                Value::Bits(width, 0.into()),
                Value::Bits(width, 1.into()),
                Value::Bits(width, sign),
                Value::Bits(width, ones),
            ]
        }
        Sort::Rounding => (0..5).map(Value::Rounding).collect(),
        Sort::Float(f) => {
            let sign = 1u128 << (f.width() - 1);
            let infinity = ((1u128 << f.exponent) - 1) << (f.precision - 1);
            let one = (f.bias() as u128) << (f.precision - 1);
            let min_normal = 1u128 << (f.precision - 1);
            let mut values = vec![Value::Float(f, infinity | 1)];
            for bits in [
                0,
                infinity,
                1,
                infinity - 1,
                one,
                min_normal,
                min_normal - 1,
            ] {
                values.push(Value::Float(f, bits));
                values.push(Value::Float(f, bits | sign));
            }
            values
        }
        _ => return Err("quantified FP refutation requires finite scalar binders".into()),
    })
}

pub(super) fn substitute(
    env: &Environment,
    expr: &SExpr,
    locals: &HashMap<String, Value>,
    binders: &[(String, Sort)],
    control: &CheckControl,
) -> Result<(Vec<SExpr>, SExpr), String> {
    let mut used = env
        .values
        .keys()
        .chain(env.functions.keys())
        .chain(locals.keys())
        .cloned()
        .collect::<HashSet<_>>();
    let mut pending = vec![expr];
    pending.extend(env.functions.values().map(|function| &function.body));
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        match &expr.kind {
            SExprKind::Atom(token) => {
                used.insert(token.text.clone());
            }
            SExprKind::List(xs) => pending.extend(xs),
        }
    }
    let mut builder = Builder {
        control,
        env: Environment {
            aliases: env.aliases.clone(),
            ..Environment::default()
        },
        used,
        candidates: HashMap::new(),
        terms: HashMap::new(),
        carriers: false,
        reflected: false,
        generated: Vec::new(),
        ordinal: 0,
        blocks: 0,
        flat: Vec::new(),
    };
    let mut replacements = locals
        .iter()
        .map(|(name, value)| {
            parse(&value.text()).map(|mut xs| (name.clone(), Rc::new(xs.remove(0))))
        })
        .collect::<Result<HashMap<_, _>, _>>()?;
    for (name, sort) in binders {
        replacements.insert(name.clone(), Rc::new(builder.fresh(expr, *sort)?));
    }
    let body = builder.term(expr, &replacements, 0)?;
    Ok((builder.generated, body))
}

pub(crate) fn refute(
    commands: &[&SExpr],
    control: &CheckControl,
    exact: bool,
) -> Result<bool, String> {
    let preparation = control.within_work(MAX_PREPARATION);
    let prepared = prepare(commands, &preparation)?;
    let refs = prepared.iter().collect::<Vec<_>>();
    let checked = if exact {
        finite::abstraction::refute_exact(&refs, control)
    } else {
        finite::abstraction::refute(&refs, control)
    }?;
    if checked {
        return Ok(true);
    }
    let Some(prepared) = prepare_with_carriers(commands, &preparation)? else {
        return Ok(false);
    };
    let refs = prepared.iter().collect::<Vec<_>>();
    if exact {
        finite::abstraction::refute_exact(&refs, control)
    } else {
        finite::abstraction::refute(&refs, control)
    }
}

pub(crate) fn refute_reflected(
    commands: &[&SExpr],
    control: &CheckControl,
    exact: bool,
) -> Result<bool, String> {
    let preparation = control.within_work(MAX_PREPARATION);
    let Some(prepared) = prepare_with_reflected(commands, &preparation)? else {
        return Ok(false);
    };
    let refs = prepared.iter().collect::<Vec<_>>();
    if !exact {
        return finite::abstraction::refute(&refs, control);
    }
    if finite::has_fp(&refs, control)? {
        return Ok(matches!(
            finite::abstraction::check_complete(&refs, control)?,
            Some(finite::Outcome::Unsat)
        ));
    }
    finite::abstraction::refute_exact(&refs, control)
}

#[cfg(test)]
mod tests;
